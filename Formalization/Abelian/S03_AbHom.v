(** * Section 12.3 Homomorphisms of abelian groups

    Part of Chapter 12 ([abelian.tex]); see [Abelian.v] for an overview
    of the chapter and [Symmetry.v] for the conventions.  The section has
    no labels; items are anchored by their content.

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
    - The construction [US grpHom(G,H) ≃ absHom(G,H)]: stated
      ([con_grpHom_absHom_stmt]).
    - The lemma that this equivalence is a homomorphism to the pointwise
      group structure: stated ([lem_grpHom_ptw_stmt]).  Its proof (Pierre
      Cagne's) is formalized for arbitrary pointed [X], [Y], up to one
      step:
      - [Lam p l :≡ ap_{k ↦ Ω(k)(l)}(p) : Ω(s)(l) = Ω(t)(l)] for
        [p : s = t] (the book's "[ap Ω]"), which preserves concatenation
        for free ([Lam_comp]);
      - at [s ≡ t ≡ cst] it is conjugated by [κ_l : Ω(cst)(l) = refl]
        ([kappa], [LamC]), and still preserves concatenation
        ([LamC_comp]);
      - the remaining step identifies [LamC p l] with [Ω(α_p)(l)], where
        [α_p : X →* ΩY] corresponds to [p] by [ptw_*] ([Pm]).  It is the
        book's "by induction ... identifies with [ap Ω]" together with
        "[Ω_g] identifies to [Ω] by path algebra": stated
        ([cagne_core_stmt]); from it the multiplicativity of
        [p ↦ Ω(α_p)] follows ([cagne_mult]).  The other route to that
        multiplicativity is the proof of [lem:grpHomOK] in Chapter 13
        ([grpHom_fun_mult], Section GrpHomOK of [Fields/S01_Rings.v]).
    - The final lemma [US grpHom(G,H) ≃ (BBG →* BBH)] (no proof in the
      book): stated ([lem_grpHom_BB_stmt]).

    NOTEs for the book text:
    - The construction says "Let [G] and [H] be abelian groups", but
      only [H] needs to be abelian, as in the definition.
    - The pasting [Ω_g] is not defined ("[TODO: defn of pasting
      triangles on both sides of a square]").
    - Lemma 12.3.3 and the [lem:grpHomOK] of Chapter 13 state the same
      fact (with [G], [H] swapped); one proof could refer to the other.
    - Typo: "the type [BG →* BBH] a is 1-type". *)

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

  (** The construction (unlabelled). *)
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

(** The proof of that lemma (Cagne), for arbitrary pointed [X], [Y]. *)
Section CagneCore.
  Context `{Funext} (X Y : Ustar).
  Local Notation c := (((fun _ => pt Y); refl) : X →* Y).

  (** The book's [ap Ω], at a loop [l]. *)
  Definition Lam {s t : X →* Y} (p : s = t) (l : pt X = pt X)
    : loops_fun s l = loops_fun t l
    := ap (fun k => loops_fun k l) p.

  Definition Lam_comp {s t u : X →* Y} (p : s = t) (q : t = u) (l : pt X = pt X)
    : Lam (q ⋅ p) l = Lam q l ⋅ Lam p l.
  Proof. destruct q. exact refl. Defined.

  Definition kappa (l : pt X = pt X) : loops_fun c l = refl
    := trans_1p _ @ ap_const l (pt Y).

  Definition LamC (p : c = c) (l : pt X = pt X) : refl (pt Y) = refl (pt Y)
    := kappa l ⋅ (Lam p l ⋅ (kappa l)⁻¹).

  Local Definition conj_comp {Z : Type} {a b : Z} (k : a = b) (x y : a = a)
    : k ⋅ ((y ⋅ x) ⋅ k⁻¹) = (k ⋅ (y ⋅ k⁻¹)) ⋅ (k ⋅ (x ⋅ k⁻¹)).
  Proof.
    destruct k. refine (trans_1p _ @ _ @ (ap011 (fun u v => u ⋅ v) (trans_1p _) (trans_1p _))^).
    exact refl.
  Defined.

  Definition LamC_comp (p q : c = c) (l : pt X = pt X)
    : LamC (q ⋅ p) l = LamC q l ⋅ LamC p l
    := ap (fun z => kappa l ⋅ (z ⋅ (kappa l)⁻¹)) (Lam_comp p q l)
       @ conj_comp (kappa l) (Lam p l) (Lam q l).

  (** The pointed map [α_p : X →* ΩY] corresponding to [p : cst = cst]. *)
  Definition Pm (p : c = c) : X →* loops Y
    := (fst (fst (ptw_star c c) p); ((trans_1p _)^ @ snd (fst (ptw_star c c) p))^).

  (** The remaining step. *)
  Definition cagne_core_stmt : Type
    := forall (p : c = c) (l : pt X = pt X), LamC p l = loops_fun (Pm p) l.

  Definition cagne_mult (core : cagne_core_stmt) (p q : c = c) (l : pt X = pt X)
    : loops_fun (Pm (q ⋅ p)) l = loops_fun (Pm q) l ⋅ loops_fun (Pm p) l
    := (core _ l)^ @ LamC_comp p q l @ ap011 (fun u v => u ⋅ v) (core q l) (core p l).
End CagneCore.

(** The last lemma of the section (unlabelled, no proof in the book). *)
Definition lem_grpHom_BB_stmt `{Univalence} : Type
  := forall G H : AbGroup, USym (grpHom (fst G) H) ≃ (BBG (fst G) →* BBG (fst H)).
