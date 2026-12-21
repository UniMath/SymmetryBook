(** * Section 12.3 Homomorphisms of abelian groups

    Part of Chapter 12 ([abelian.tex]); see [Abelian.v] for an overview
    of the chapter and [Symmetry.v] for the conventions.  Unlabelled items
    are anchored by their content.

    ** Summary of this formalization

    - [pmap_isGrpd]: for connected [X] and a 2-type [Y], the type
      [X →* Y] is a groupoid.  The book says "since [BBH] is a 2-type,
      [BG →* BBH] is a 1-type"; this also needs [BG] to be connected
      (the proof: a pointed homotopy between two pointed homotopies is
      determined by its value at the point, [conn_dep_eq]).
    - Definition of [grpHom(G,H) :≡ Aut_{BG →* BBH}(cst)] ([grpHom],
      with [cst_BBH]), for the large [BBH] of Section 12.2 ([BBG]), so
      [grpHom(G,H)] lives one universe up.  With the [U]-small copy of
      [BBH] obtained by replacement (footnote in 12.2.3, [BBab]), the
      type [BG →* BBH] is [U]-small, and so is [grpHom_small] (checked
      by [grpHom_same]).
    - Construction [con:set-bij-enriched-hom-to-abs]
      [US grpHom(G,H) ≃ absHom(G,H)] ([con_grpHom_absHom]), following
      the book's chain ([grpHom_chain]): [USym_AutG_eqv], [ptw_*] by
      induction ([ptw_ind_eqv]), [Pm_eqv], postcomposition with a pointed
      equivalence [E : Ω(BB H) ≃* BK] ([pcomp_eqv]), [Hom ≃ absHom]
      ([abstr_hom_eqv]).  The chain makes sense for any group [H]
      ([grpHomG]): [Ω(BB H)] is [BZ(H)] ([BBloops_center_pEqv]), so
      [US grpHom(G,H) ≃ absHom(G, Z(H))] ([grpHom_center_eqv]);
      abelianness of [H] is used only for [Z(H) = H] ([BBloops_pEqv]).
    - The lemma that this equivalence is a homomorphism to the pointwise
      group structure ([lem_grpHom_ptw], via [grpHom_chain_mult], for
      any [H] and [E]).  Its proof (Cagne's, generalizing the constant
      pointed map) is formalized for arbitrary pointed [X], [Y]:
      - the pasting [β ◁ α ▷ β'] of the footnote ([paste], by path
        induction), and [apd e (l)] seen as a square ([natsq]);
      - equation [eq:dependent-loopspace-comp]: the dependent loop space
        operation [Ω_d] ([Omd], via [OmdG] for paths with free endpoints),
        with [ptw_*] by induction ([ptw_star_ind]);
      - the "quick induction": [Ω_d(ptw_*(p)) = (ap Ω p)⁻¹] ([Omd_ptw]);
        it needs the generalization to paths [l : x0 = x1] with
        separate pointings at both ends ([OmdG_refl]), since [l] is a
        loop;
      - at [s ≡ t ≡ cst], [Ω_d] is [Ω] of the corresponding map
        [X →* ΩY] ([Pm]), up to [κ_l : Ω(cst)(l) = refl] ([Omd_cst]).
        "Immediate modulo path algebra": the algebra ([paste_beta],
        [paste_k], [paste_cst_alg]) ends in a 2-loop, which cannot be
        eliminated by induction, but only [ap_idmap] is needed;
      - so [ϑ(p)(l) = κ·(ap Ω p)(l)⁻¹·κ⁻¹] ([cagne_core]), [ϑ(q·p) =
        ϑ(p)·ϑ(q)] ([cagne_mult_rev], [ap Ω] preserving and [⁻¹]
        reversing concatenation), and [ϑ(q·p) = ϑ(q)·ϑ(p)] by
        Eckmann-Hilton in [Ω²Y] ([cagne_mult]; the book: "[H] is
        abelian"; here the values are in [Ω²(BB H) = Z(H)]).
      The other proof of this fact is that of [lem:grpHomOK] in Chapter
      13 ([grpHom_fun_mult], Section GrpHomOK of [Fields/S01_Rings.v]).
    - The final lemma [US grpHom(G,H) ≃ (BBG →* BBH)] (no proof in the
      book): stated ([lem_grpHom_BB_stmt]).

    NOTEs for the book text:
    - The construction holds for any group [H], with [Z(H)] in place of
      [H] ([grpHom_center_eqv]): [Ω(BB H)] is [BZ(H)].  The lemma after
      it then needs no hypothesis either: in Cagne's proof the
      concluding commutativity is that of [Z(H) = Ω²(BB H)].
    - "since [BBH] is a 2-type, [BG →* BBH] is a 1-type" also needs [BG]
      to be connected ([pmap_isGrpd]).
    - In the constant case, the horizontal sides [ap_{cst}(g)] are
      identified with [refl] only up to the path [κ_g].
    - Lemma 12.3.3 and the [lem:grpHomOK] of Chapter 13 state the same
      fact (with [G], [H] swapped); one proof could refer to the other. *)

From HoTT Require Import
  Basics Types.Sigma Types.Prod Types.Equiv Types.Bool Types.Universe
  Types.Forall Types.Paths Cubical.DPath Truncations.Core
  Truncations.SeparatedTrunc Universes.TruncType Colimits.Quotient
  Spaces.Nat.Core Spaces.Nat.Factorial Spaces.Nat.Division
  Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite
  Spaces.List.Core Spaces.Int Spaces.Circle.
From SymmetryBook Require Export Abelian.S02_AbelianGroups.

Local Open Scope uf_scope.

(** ** 12.3 Homomorphisms of abelian groups *)

(** Pointed maps from a connected type into a 2-type form a groupoid. *)
Definition conn_dep_eq `{Funext} {X : Type} (cX : isConn X) (x0 : X) {P : X -> Type}
  (u v : forall x, P x) (hp : forall x, isProp (u x = v x)) (e : u x0 = v x0) : u = v
  := path_forall _ _ (conn_prop_ind cX x0 (fun x => u x = v x) hp e).

Local Instance trans_l_isequiv {A : Type} {a b c : A} (p : a = b)
  : IsEquiv (fun t : b = c => trans p t).
Proof.
  refine (isequiv_adjointify _ (fun t => trans p⁻¹ t) _ _); intro t; destruct t.
  - exact (trans_pV p).
  - exact (trans_Vp p).
Defined.

Definition pmap_isGrpd `{Funext} (X Y : Ustar) (cX : isConn (utype X))
  (tY : is2Type (utype Y)) : isGrpd (X →* Y).
Proof.
  intros f g.
  refine (is_ntype_Eqv 0 (Eqv_inv (ptw_star f g)) _).
  intros [h c] [h' c'].
  intros r r'.
  set (F := fun k : forall x, fst f x = fst g x => k (pt X) ⋅ snd f).
  assert (sc : forall (k : h = h'), IsHProp (transport (fun k => F k = snd g) k c = c')).
  { intro k. apply isProp_IsHProp. exact (tY _ _ _ _ _ _). }
  refine ((eta_path_sigma r)^ @ _ @ eta_path_sigma r').
  assert (e : r..1 = r'..1).
  { apply (equiv_inj apD10).
    refine (conn_dep_eq cX (pt X) _ _ (fun x => tY _ _ _ _ _ _) _).
    pose (u := (transport_paths_Fl r..1 c)^ @ r..2 @ ((transport_paths_Fl r'..1 c)^ @ r'..2)^).
    pose (v := ap inverse (cancelR _ _ _ u)).
    pose (w := (inv_V _)^ @ v @ inv_V _ : ap F r..1 = ap F r'..1).
    pose (W := fun t : fst f (pt X) = fst g (pt X) => t ⋅ snd f).
    apply (equiv_inj (ap W)).
    exact ((ap (ap W) (ptw_ev r..1 (pt X)))
           @ (ap_compose (S06_ProductTypes.ev (pt X)) W r..1)^ @ w
           @ ap_compose (S06_ProductTypes.ev (pt X)) W r'..1 @ (ap (ap W) (ptw_ev r'..1 (pt X)))^). }
  apply (ap (path_sigma_uncurried _ _ _)).
  refine (path_sigma_hprop (r..1; r..2) (r'..1; r'..2) e).
Defined.

(** Definition of [grpHom(G,H)] (unlabelled). *)
Section GrpHom.
  Context `{Univalence} (G : Group) (K : AbGroup).

  Definition cst_BBH : BG G →* BBG (fst K) := ((fun _ => pt (BBG (fst K))); refl).

  Definition grpHom : Group
    := AutG (pmap_isGrpd (BG G) (BBG (fst K)) (BG_isConn G) (BBG_is2Type (fst K))) cst_BBH.

  (** With [BBH] replaced by its [U]-small copy (footnote to
      [thm:abelian-groups-weq-sc2types]), [BG →* BBH] is [U]-small and so
      is [grpHom(G,H)]; no further use of replacement is needed. *)
  Definition cst_BBH_small (rep : Replacement) : BG G →* fst (BBab rep K)
    := ((fun _ => pt (fst (BBab rep K))); refl).

  Definition grpHom_small (rep : Replacement) : Group
    := AutG (pmap_isGrpd (BG G) (fst (BBab rep K)) (BG_isConn G) (BBab_is2Type rep K))
         (cst_BBH_small rep).

  (** Construction [con:set-bij-enriched-hom-to-abs]. *)
  Definition con_grpHom_absHom_stmt : Type
    := USym grpHom ≃ absHom (abstr G) (abstr (fst K)).

  (** The lemma after it (unlabelled): the equivalence sends
      concatenation to the pointwise multiplication. *)
  Definition lem_grpHom_ptw_stmt : Type
    := {e : USym grpHom ≃ absHom (abstr G) (abstr (fst K)) &
         forall (p q : USym grpHom) (g : USym G),
           fst (fst e (q ⋅ p)) g = fst (fst e q) g ⋅ fst (fst e p) g}.
End GrpHom.

(** [grpHom_small] stays in the universe of [G] and [H]. *)
Definition grpHom_same@{a b +} `{Univalence} (rep : Replacement)
  : Group@{a a b} -> AbGroup@{a a b} -> Group@{a a b}
  := fun G K => grpHom_small G K rep.

(** The proof of that lemma (Cagne), for arbitrary pointed [X], [Y].

    The pasting [β ◁ α ▷ β'] of the footnote, by path induction, in the
    orientation [β : k·a = b], [α : τ·k = k'·σ], [β' : k'·a' = b'] (the
    book's [t_0 = e(sh)·s_0]). *)
Definition paste {Y : Type} {y y' u u' v v' : Y} {σ : u = u'} {τ : v = v'}
  {k : u = v} {k' : u' = v'} {a : y = u} {b : y = v} {a' : y' = u'} {b' : y' = v'}
  (β : k ⋅ a = b) (α : τ ⋅ k = k' ⋅ σ) (β' : k' ⋅ a' = b')
  : b'⁻¹ ⋅ (τ ⋅ b) = a'⁻¹ ⋅ (σ ⋅ a).
Proof.
  destruct β, β', a, a', k, k'. change (τ ⋅ refl = σ) in α. destruct α, τ. exact refl.
Defined.

(** The square [apd e (l)], seen through transport (the book's "slight
    abuse"); by induction on [l]. *)
Definition natsq {X Y : Type} {f g : X -> Y} (e : forall x, f x = g x) {x0 x1 : X}
  (l : x0 = x1) : ap g l ⋅ e x0 = e x1 ⋅ ap f l
  := match l with refl => (trans_1p (e x0))⁻¹ end.

(** The dependent loop space operation [Ω_d], for a path [l] with free
    endpoints and pointings at both ends. *)
Definition OmdG {X Y : Type} {s t : X -> Y} (e : forall x, s x = t x) {x0 x1 : X}
  (l : x0 = x1) {y y' : Y} {a : y = s x0} {b : y = t x0} {a' : y' = s x1} {b' : y' = t x1}
  (β : e x0 ⋅ a = b) (β' : e x1 ⋅ a' = b')
  : b'⁻¹ ⋅ (ap t l ⋅ b) = a'⁻¹ ⋅ (ap s l ⋅ a)
  := paste β (natsq e l) β'.

(** For the "quick induction". *)
Definition paste_refl {Y : Type} {y y' u : Y} (a : y = u) (a' : y' = u)
  : paste (σ := refl) (τ := refl) (k := refl) (k' := refl) (a := a) (a' := a')
      refl refl refl = refl.
Proof. destruct a, a'. exact refl. Defined.

Definition OmdG_refl {X Y : Type} (f : X -> Y) {x0 x1 : X} (l : x0 = x1) {y y' : Y}
  (a : y = f x0) (a' : y' = f x1)
  : OmdG (fun x => refl (f x)) l (a := a) (a' := a') refl refl = refl.
Proof. destruct l. exact (paste_refl a a'). Defined.

(** For the constant case: [Ω_d] identifies with [Ω] ("modulo path
    algebra"). *)
Definition paste_beta {Y : Type} {y y' u u' v v' : Y} {σ : u = u'} {τ : v = v'}
  {k : u = v} {k' : u' = v'} {a : y = u} {b : y = v} {a' : y' = u'} {b' : y' = v'}
  (β : k ⋅ a = b) (α : τ ⋅ k = k' ⋅ σ) (β' : k' ⋅ a' = b')
  : paste β α β'
    = paste refl α refl
      ⋅ ((ap (fun z => (k' ⋅ a')⁻¹ ⋅ (τ ⋅ z)) β)⁻¹ ⋅ (ap (fun z => z⁻¹ ⋅ (τ ⋅ b)) β')⁻¹).
Proof. destruct β, β'. exact (trans_1p _)⁻¹. Defined.

Definition paste_k {Y : Type} {y v : Y} (k : y = v)
  : paste (σ := refl) (τ := refl) (a := refl) (a' := refl) refl (trans_1p k)⁻¹ refl
    = trans_pV (k ⋅ refl).
Proof. destruct k. exact refl. Defined.

Definition paste_cst_alg {Y : Type} {y : Y} (k : y = y) (β β' : k ⋅ refl = refl)
  : trans_pV (k ⋅ refl)
      ⋅ ((ap (fun z => (k ⋅ refl)⁻¹ ⋅ (refl ⋅ z)) β)⁻¹
         ⋅ (ap (fun z : y = y => z⁻¹ ⋅ (refl ⋅ refl)) β')⁻¹)
    = (((trans_1p k)^ @ β')^)⁻¹ ⋅ ((trans_1p k)^ @ β)^.
Proof.
  revert β β'. generalize (trans_1p k). generalize (k ⋅ refl). intros w γ. destruct γ.
  intros β β'. revert β. revert w β'. refine (paths_ind_r _ _ _). intro β.
  exact (trans_1p _ @ ap symm (ap_idmap β) @ ap inverse (concat_1p β)^).
Defined.

Definition kappaG {X Y : Type} {x0 x1 : X} (l : x0 = x1) (y : Y)
  : refl⁻¹ ⋅ (ap (fun _ => y) l ⋅ refl) = refl
  := trans_1p _ @ ap_const l y.

Definition OmdG_cst {X Y : Type} {y : Y} (e : X -> y = y) {x0 x1 : X} (l : x0 = x1)
  (β : e x0 ⋅ refl = refl) (β' : e x1 ⋅ refl = refl)
  : kappaG l y ⋅ (OmdG (s := fun _ => y) (t := fun _ => y) e l β β' ⋅ (kappaG l y)⁻¹)
    = (((trans_1p _)^ @ β')^)⁻¹ ⋅ (ap e l ⋅ ((trans_1p _)^ @ β)^).
Proof.
  destruct l. refine (trans_1p _ @ _).
  change (paste (σ := refl) (τ := refl) (a := refl) (a' := refl) β (trans_1p (e x0))⁻¹ β' = (((trans_1p (e x0))^ @ β')^)⁻¹ ⋅ ((trans_1p (e x0))^ @ β)^).
  refine (paste_beta β _ β' @ _).
  refine (ap (fun z => z ⋅ _) (paste_k (e x0)) @ _).
  exact (paste_cst_alg (e x0) β β').
Defined.

Local Definition symm_trans' {Z : Type} {a b c : Z} (p : a = b) (q : b = c)
  : (q ⋅ p)⁻¹ = p⁻¹ ⋅ q⁻¹.
Proof. destruct p, q. exact refl. Defined.

Section CagneCore.
  Context `{Funext} (X Y : Ustar).
  Local Notation c := (((fun _ => pt Y); refl) : X →* Y).
  Local Notation Hpt s t := {e : forall x, fst s x = fst t x & e (pt X) ⋅ snd s = snd t}.

  (** The book's [ap Ω], at a loop [l]. *)
  Definition Lam {s t : X →* Y} (p : s = t) (l : pt X = pt X)
    : loops_fun s l = loops_fun t l
    := ap (fun k => loops_fun k l) p.

  Definition Lam_comp {s t u : X →* Y} (p : s = t) (q : t = u) (l : pt X = pt X)
    : Lam (q ⋅ p) l = Lam q l ⋅ Lam p l.
  Proof. destruct q. exact refl. Defined.

  (** Equation [eq:dependent-loopspace-comp]: [(s = t) ≃ Hpt s t → ∏_l Ω(t)(l) = Ω(s)(l)],
      with [ptw_*] by induction ([ptw_star_ind]). *)
  Definition Omd {s t : X →* Y} (w : Hpt s t) (l : pt X = pt X)
    : loops_fun t l = loops_fun s l
    := OmdG (fst w) l (snd w) (snd w).

  (** The "quick induction": the composition is [(ap Ω)⁻¹]. *)
  Definition Omd_ptw {s t : X →* Y} (p : s = t) (l : pt X = pt X)
    : Omd (ptw_star_ind p) l = (Lam p l)⁻¹.
  Proof. destruct p. exact (OmdG_refl _ l (snd s) (snd s)). Defined.

  Definition kappa (l : pt X = pt X) : loops_fun c l = refl := kappaG l (pt Y).

  (** The pointed map [X →* ΩY] corresponding to [w : Hpt cst cst]. *)
  Definition Pm (w : Hpt c c) : X →* loops Y := (fst w; ((trans_1p _)^ @ snd w)^).

  (** At [s ≡ t ≡ cst], [Ω_d] is [Ω], up to [κ]. *)
  Definition Omd_cst (w : Hpt c c) (l : pt X = pt X)
    : kappa l ⋅ (Omd w l ⋅ (kappa l)⁻¹) = loops_fun (Pm w) l
    := OmdG_cst (fst w) l (snd w) (snd w).

  Definition conj_kappa (l : pt X = pt X) (z : loops_fun c l = loops_fun c l)
    : refl (pt Y) = refl (pt Y)
    := kappa l ⋅ (z ⋅ (kappa l)⁻¹).

  Local Definition conj_comp {Z : Type} {a b : Z} (k : a = b) (x y : a = a)
    : k ⋅ ((y ⋅ x) ⋅ k⁻¹) = (k ⋅ (y ⋅ k⁻¹)) ⋅ (k ⋅ (x ⋅ k⁻¹)).
  Proof.
    destruct k. refine (trans_1p _ @ _ @ (ap011 (fun u v => u ⋅ v) (trans_1p _) (trans_1p _))^).
    exact refl.
  Defined.

  (** Combining both: [ϑ(p)(l) = κ·(ap Ω p)(l)⁻¹·κ⁻¹]. *)
  Definition cagne_core (p : c = c) (l : pt X = pt X)
    : conj_kappa l (Lam p l)⁻¹ = loops_fun (Pm (ptw_star_ind p)) l
    := ap (conj_kappa l) (Omd_ptw p l)^ @ Omd_cst _ l.

  (** Hence [ϑ(q·p) = ϑ(p)·ϑ(q)], order reversed... *)
  Definition cagne_mult_rev (p q : c = c) (l : pt X = pt X)
    : loops_fun (Pm (ptw_star_ind (q ⋅ p))) l
      = loops_fun (Pm (ptw_star_ind p)) l ⋅ loops_fun (Pm (ptw_star_ind q)) l
    := (cagne_core (q ⋅ p) l)^
       @ ap (fun z => conj_kappa l z⁻¹) (Lam_comp p q l)
       @ ap (conj_kappa l) (symm_trans' (Lam p l) (Lam q l))
       @ conj_comp (kappa l) (Lam q l)⁻¹ (Lam p l)⁻¹
       @ ap011 (fun u v => u ⋅ v) (cagne_core p l) (cagne_core q l).

  (** ... and, the values being in [Ω²Y], which is abelian
      ([eckmann_hilton_trans]; the book: "[H] is abelian"), [ϑ(q·p) = ϑ(q)·ϑ(p)]. *)
  Definition cagne_mult (p q : c = c) (l : pt X = pt X)
    : loops_fun (Pm (ptw_star_ind (q ⋅ p))) l
      = loops_fun (Pm (ptw_star_ind q)) l ⋅ loops_fun (Pm (ptw_star_ind p)) l
    := cagne_mult_rev p q l @ eckmann_hilton_trans _ _.
End CagneCore.

(** *** Construction [con:set-bij-enriched-hom-to-abs] *)

(** Postcomposition with a pointed equivalence is an equivalence: on
    [∑_f pt = f(pt)] it is postcomposition on the functions and
    [q ↦ e_pt · ap_e(q)] on the fibers.  (No univalence, so that [Y] and
    [Z] may live in different universes.) *)
Definition pcomp_isEquiv `{Funext} {X Y Z : Ustar} (e : Y ≃* Z)
  : isEquiv (fun f : X →* Y => pcomp (fst e) f).
Proof.
  destruct e as [[e0 ep] ee].
  assert (E : IsEquiv e0) by exact (IsEquiv_of_isEquiv ee).
  refine (isEquiv_of_IsEquiv _
            (H := isequiv_functor_sigma
                    (P := fun f : utype X -> utype Y => pt Y = f (pt X))
                    (Q := fun g : utype X -> utype Z => pt Z = g (pt X))
                    (f := fun f => e0 o f)
                    (g := fun f q => trans ep (ap e0 q)))).
  intro f. pose proof (@isequiv_ap _ _ e0 E (pt Y) (f (pt X))).
  change (IsEquiv ((fun t => trans ep t) o ap e0 (x := pt Y) (y := f (pt X)))). exact _.
Defined.

Definition pcomp_eqv `{Funext} {X Y Z : Ustar} (e : Y ≃* Z) : (X →* Y) ≃ (X →* Z)
  := (fun f => pcomp (fst e) f; pcomp_isEquiv e).

(** [Ω(BB L) ≃* B Z(L)] for any group [H]: [Ω(BB L)] is the component of
    [refl] in [BH = BH], and [Z(L) :≡ Aut_{BH ≃ BH}(id)]. *)
Definition BBloops_center_pEqv `{Univalence} (L : Group)
  : loops (BBG L) ≃* BG (grpcenter L)
  := ((fun l => comp_idtoeqv (utype (BG L)) (fst (univcover_loops_eqv (utype (BG L))) l); refl);
      snd (Eqv_of_Equiv (comp_idtoeqv (utype (BG L))
                           oE Equiv_of_Eqv (univcover_loops_eqv (utype (BG L)))))).

Section ConGrpHom.
  Context `{Univalence} (G L : Group).
  Local Notation c := (((fun _ => pt (BBG L)); refl) : BG G →* BBG L).

  (** [grpHom(G,L)] makes sense for any group [H]. *)
  Definition grpHomG : Group
    := AutG (pmap_isGrpd (BG G) (BBG L) (BG_isConn G) (BBG_is2Type L)) c.

  (** The third step of the chain: [Hpt(cst,cst) ≃ (BG →* Ω BB L)]. *)
  Definition Pm_eqv : Hpt c c ≃ (BG G →* loops (BBG L)).
  Proof.
    refine (mkEqv (Pm (BG G) (BBG L)) (fun f => (fst f; trans_1p _ @ (snd f)^)) _ _).
    - intros [e e0]. exact (ap (fun z => (e; z) : Hpt c c)
                              (ap (concat _) (inv_V _) @ concat_p_Vp _ _)).
    - intros [e e0]. exact (ap (fun z => (e; z) : BG G →* loops (BBG L))
                              (ap inverse (concat_V_pp _ _) @ inv_V _)).
  Defined.

  (** The chain, for any pointed equivalence [E : Ω(BB L) ≃* BK]. *)
  Definition grpHom_chain {K : Group} (E : loops (BBG L) ≃* BG K)
    : USym grpHomG ≃ absHom (abstr G) (abstr K)
    := Eqv_comp (USym_AutG_eqv _ c)
       (Eqv_comp (ptw_ind_eqv c c)
       (Eqv_comp Pm_eqv
       (Eqv_comp (pcomp_eqv E)
       (Eqv_comp (mkEqv (fun k => mkhom k) (fun f => Bf f) (fun k => refl)
                          (fun f => match f with inc k => refl end))
                 (abstr_hom_eqv G K))))).

  (** For any [H]: [US grpHom(G,L) ≃ absHom(G, Z(L))]. *)
  Definition grpHom_center_eqv : USym grpHomG ≃ absHom (abstr G) (abstr (grpcenter L))
    := grpHom_chain (BBloops_center_pEqv L).

End ConGrpHom.

(** [Ω] of any pointed map preserves concatenation. *)
Definition loops_fun_trans {X Y : Ustar} (k : X →* Y) (g g' : pt X = pt X)
  : loops_fun k (g' ⋅ g) = loops_fun k g' ⋅ loops_fun k g.
Proof. destruct X as [A x], Y as [B y], k as [k0 kp]. exact (loops_fun_comp x k0 y kp g g'). Defined.

(** The lemma after the construction: the chain sends concatenation to
    the pointwise multiplication, by Cagne's proof ([cagne_mult]). *)
Definition grpHom_chain_mult `{Univalence} (G L : Group) {K : Group}
  (E : loops (BBG L) ≃* BG K) (p q : USym (grpHomG G L)) (g : USym G)
  : fst (fst (grpHom_chain G L E) (q ⋅ p)) g
    = fst (fst (grpHom_chain G L E) q) g ⋅ fst (fst (grpHom_chain G L E) p) g.
Proof.
  change (loops_fun (pcomp (fst E) (Pm _ _ (ptw_star_ind (ap fst (q ⋅ p))))) g
          = loops_fun (pcomp (fst E) (Pm _ _ (ptw_star_ind (ap fst q)))) g
            ⋅ loops_fun (pcomp (fst E) (Pm _ _ (ptw_star_ind (ap fst p)))) g).
  refine (ap (fun r => loops_fun (pcomp (fst E) (Pm _ _ (ptw_star_ind r))) g) (ap_trans fst p q) @ _).
  refine (loops_fun_pcomp _ _ g @ _).
  refine (ap (loops_fun (fst E)) (cagne_mult (BG G) (BBG L) (ap fst p) (ap fst q) g) @ _).
  refine (loops_fun_trans (fst E) _ _ @ _).
  exact (ap011 (fun a b => a ⋅ b) (loops_fun_pcomp _ _ g)^ (loops_fun_pcomp _ _ g)^).
Defined.

(** Construction [con:set-bij-enriched-hom-to-abs] for abelian [H], with
    [Ω(BB H) ≃* BH] ([BBloops_pEqv]), and the lemma after it. *)
Definition con_grpHom_absHom `{Univalence} (G : Group) (K : AbGroup)
  : con_grpHom_absHom_stmt G K
  := grpHom_chain G (fst K) (BBloops_pEqv (fst K) (snd K)).

Definition lem_grpHom_ptw `{Univalence} (G : Group) (K : AbGroup)
  : lem_grpHom_ptw_stmt G K
  := (con_grpHom_absHom G K; grpHom_chain_mult G (fst K) (BBloops_pEqv (fst K) (snd K))).

(** The last lemma of the section (unlabelled, no proof in the book). *)
Definition lem_grpHom_BB_stmt `{Univalence} : Type
  := forall G H : AbGroup, USym (grpHom (fst G) H) ≃ (BBG (fst G) →* BBG (fst H)).
