(** * Section 12.2 Abelian groups

    Part of Chapter 12 ([abelian.tex]); see [Abelian.v] for an overview
    of the chapter and [Symmetry.v] for the conventions.

    ** Summary of this formalization

    Helpers: [conn_prop_ind] (a family of propositions over a connected
    type holds once it holds at one point), [conn_htpy_eq], [Eqv_isGrpd].

    12.2.1 Center of a group:
    - Definition of the center (unlabelled): [grpcenter G] is
      [Aut_{BG≃BG}(id)].  Following the marginal note we use [BG ≃ BG]
      instead of [BG = BG]; this keeps [Z(G)] in the universe of [G].
      [grpcenterinc : Hom(Z(G), G)] has [B grpcenterinc :≡ ev_sh],
      pointed by [refl].  [ap ev_sh p = p(sh)] ([ap_ev_sh], with
      [p(x) :≡ pev p x]); the square of the marginal figure
      ([center_square]); elements of [Z(G)] give central elements
      ([center_comm]).
    - Corollary [lemma:center-inc-inj-on-paths] ([center_inc_inj]) is
      proved first, by steps 2 and 3 of the book's proof of
      [lemma:center-is-subgroup]: [pev_equiv] identifies loops at [id]
      with homotopies [∏_x x = x], and those are determined by their value
      at [sh] ([conn_htpy_eq]).  Lemma [lemma:center-is-subgroup]
      ([center_is_subgroup]) then follows from [ismono_isCovering]
      (lemma [lem:SubG=MonoG]).
    - Lemma [lemma:center-inc-surj-on-paths] ([center_inc_surj]), with
      the type family [T] of the book; [Σ_q T(q)] at [sh] is shown
      contractible directly, with center [(g, g central)], instead of by
      the chain of equivalences.
    - The equation after it, [USym Z(G) ≃ Σ_g ∏_h gh = hg]
      ([center_eqv]).
    - Lemma [def:abelian-groups] ([def_abelian_groups]: [isAb_isIso],
      [isIso_isAb]), via [conn_isEquiv_iff_point].

    12.2.2 Universal covering and simple connectedness:
    - [isSimplyConn]; the universal covering [univcover a] (pointed:
      [univcover_ptd], with projection [univcover_fst], a covering:
      [univcover_fst_covering]); [strunc_comp], [trp_strunc].
    - Equation [eq:id-types-universal-cover] ([univcover_paths_eqv]).
    - Lemma [lemma:universal-cover-simply-connected]
      ([univcover_isSimplyConn]; [univcover_loops_eqv] identifies the
      loops with the component of [refl a]).
    - Lemma [lemma:universal-cover-is-universal]: stated
      ([lemma_universal_cover_is_universal_stmt]).  The core of the
      proof is formalized: evaluation at the base point,
      [(∏_{u} P(fst u)) → P(a)], is an equivalence for set-valued [P]
      ([univcover_eval_isEquiv]).  What is left is to turn pointed maps
      [h] with [fst = g ∘ h] into sections [∏_u fiber_g(fst u)].

    12.2.3 Abelian groups and simply connected 2-types:
    - [is2Type], [UUsc2]; [BBG G :≡ univcover_ptd(BG)] in the universe of
      types (one universe up, as in the footnote), a 2-type
      ([BBG_is2Type], via equation [eq:]) and simply connected
      ([BBG_sc2]).  This holds for any group, as the footnote
      remarks.
    - Equation [eq:horizontal-comp] ([horizontal_comp]); the
      Eckmann-Hilton argument: [Ω(A,a)] is an abelian group for a pointed
      simply connected 2-type ([loopsG], [loopsG_isAb]).
    - [Ω(BB G) ≃ G] for abelian [G], as a pointed equivalence of
      classifying types ([BBloops_pEqv]; [comp_idtoeqv] passes from
      [BG = BG] to [BG ≃ BG]).
    - Equation [eq:loopspace-A-abelian] ([loopspace_A_abelian]): from
      [def:abelian-groups] for the abelian group [Ω(A,a)].
    - Theorem [thm:abelian-groups-weq-sc2types]: stated
      ([thm_abelian_groups_weq_sc2types_stmt]); the converse pointed
      equivalence [Φ : (A,a) ≃* BB(Ω(A,a))] is stated
      ([BB_loops_converse_stmt]).
    - The footnote: [BB G] is locally [U]-small ([BBG_locSmall], via
      [eq:] and univalence) and connected, so replacement
      ([replacement_component]) gives a [U]-small copy [BBG_small], a
      pointed simply connected 2-type with [BBG_small_pEqv].  The map
      [BBab : AbGroup → UUsc2] of the theorem uses it; [BBab_same] checks
      that it stays in one universe.  The theorem is stated as
      [isEquiv (BBab rep)] for every replacement instance [rep].

    12.2.4 Higher deloopings:
    - Definition (Wärn) of [X]-torsors [TX] and [TXast]; lemma (Wärn)
      ([warn_delooping]: [Ω(TX,t) ≃* X] when [TX_*] is contractible).
    - Exercise [xca:sections-as-dependent-functions] ([secfun],
      [xca_sections_as_dependent_functions]).
    - Lemma [lem:warn-abelian-group]: stated
      ([lem_warn_abelian_group_stmt]).

    NOTEs for the book text:
    - 12.2.1, before [lemma:center-is-subgroup]: "[ap φ = (q ↦
      p(sh)⁻¹ q p(sh))]" does not typecheck, since [p(sh) : sh = φ(sh)].
      It should be [q ↦ p(sh) q p(sh)⁻¹], as in the marginal figure.
    - The label [eq:] (12.2.3) is empty.
    - [thm:abelian-groups-weq-sc2types] carries "\MB{Give equivalences
      here.}"; the footnote's remark that much of the proof does not use
      that [G] is abelian is confirmed: [BBG_is2Type] and [BBG_sc2] hold
      for all groups.

    Left out: the proof of [lemma:universal-cover-is-universal] (see
    above), of [thm:abelian-groups-weq-sc2types] (the converse [Φ] and
    the resizing), and of [lem:warn-abelian-group]; the remark after
    [def:abelian-groups] (informal). *)

From HoTT Require Import
  Basics Types.Sigma Types.Prod Types.Equiv Types.Bool Types.Universe
  Types.Forall Types.Paths Cubical.DPath Truncations.Core
  Truncations.SeparatedTrunc Universes.TruncType Colimits.Quotient
  Spaces.Nat.Core Spaces.Nat.Factorial Spaces.Nat.Division
  Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite
  Spaces.List.Core Spaces.Int Spaces.Circle.
From SymmetryBook Require Export FinGroups.FinGroups.

Local Open Scope uf_scope.

(** ** 12.2 Abelian groups *)

(** Helpers. *)
Definition conn_prop_ind {A : Type} (cA : isConn A) (a : A) (P : A -> Type)
  (hP : forall x, isProp (P x)) (pa : P a) (x : A) : P x
  := ptrunc_rec (hP x) (fun p : a = x => trp P p pa) (snd cA a x).

Definition Eqv_isGrpd `{Funext} {X Y : Type} (gY : isGrpd Y) : isGrpd (X ≃ Y).
Proof.
  apply (IsTrunc_ntype 1). pose proof (isGrpd_IsTrunc gY).
  unfold Eqv. exact _.
Defined.

Definition conn_htpy_eq `{Funext} {X Y : Type} (cX : isConn X) (gY : isGrpd Y) (x0 : X)
  {f g : X -> Y} (h h' : forall x, f x = g x) (e : h x0 = h' x0) : h = h'
  := path_forall _ _ (conn_prop_ind cX x0 (fun x => h x = h' x) (fun x => gY _ _ _ _) e).

(** *** 12.2.1 Center of a group *)

Section Center.
  Context `{Univalence} (G : Group).
  Local Notation BGd := (utype (BG G)).

  Definition BGeqv_isGrpd : isGrpd (BGd ≃ BGd) := Eqv_isGrpd (BG_isGrpd G).

  (** Definition of the center (unlabelled): [Z(G) :≡ Aut_{BG≃BG}(id)];
      the marginal note allows [BG ≃ BG] for [BG = BG]. *)
  Definition grpcenter : Group := AutG BGeqv_isGrpd (idEqv BGd).

  Local Notation BZ := (utype (BG grpcenter)).
  Local Notation z0 := (pt (BG grpcenter)).

  Definition ev_sh : BZ -> BGd := fun w => fst (fst w) (sh G).

  (** The homomorphism [z_G : Hom(Z(G), G)] with [B z_G :≡ ev_sh]. *)
  Definition grpcenterinc : Hom grpcenter G := mkhom ((ev_sh; refl) : BG grpcenter →* BG G).

  (** [p(x)] for [p : id = φ]. *)
  Definition pev {w : BZ} (p : z0 = w) : forall x : BGd, x = fst (fst w) x
    := ptw (ap fst (ap fst p)).

  (** [ap_{B z_G}(p) = p(sh)], by induction on [p]. *)
  Definition ap_ev_sh {w : BZ} (p : z0 = w) : ap ev_sh p = pev p (sh G)
    := match p with refl => refl end.

  (** The marginal figure: [ap_φ(q) p(x) = p(x') q]. *)
  Definition center_square {w : BZ} (p : z0 = w) {x x' : BGd} (q : x = x')
    : ap (fst (fst w)) q ⋅ pev p x = pev p x' ⋅ q.
  Proof. destruct q. exact (trans_1p _)^. Defined.

  (** For [φ ≡ id]: [p(sh)] commutes with every [g]. *)
  Definition center_comm (p : z0 = z0) (g : sh G = sh G)
    : g ⋅ pev p (sh G) = pev p (sh G) ⋅ g
    := ap (fun t => t ⋅ pev p (sh G)) (ap_idmap g)^ @ center_square p g.

  Definition pev_equiv : (z0 = z0) <~> (forall x : BGd, x = x)
    := (Build_Equiv _ _ apD10 _)
       oE (Build_Equiv (idEqv BGd = idEqv BGd) (id BGd = id BGd) pr1_path
             (@isequiv_pr1_path_hprop (BGd -> BGd) (fun f => isEquiv f) _ (idEqv BGd) (idEqv BGd)))
       oE (Build_Equiv (z0 = z0) (idEqv BGd = idEqv BGd) pr1_path
             (@isequiv_pr1_path_hprop (BGd ≃ BGd) (fun x => ptrunc (idEqv BGd = x)) _ z0 z0)).

  Definition pev_equiv_pev (p : z0 = z0) : pev_equiv p = pev p := refl.

  (** Steps 2 and 3 of the proof of [lemma:center-is-subgroup]. *)
  Definition ap_ev_sh_cancel (p p' : z0 = z0) (e : ap ev_sh p = ap ev_sh p') : p = p'.
  Proof.
    apply (equiv_inj pev_equiv).
    exact (conn_htpy_eq (f := idmap) (g := idmap) (BG_isConn G) (BG_isGrpd G) (sh G) _ _
             ((ap_ev_sh p)^ @ e @ ap_ev_sh p')).
  Defined.

  Definition ap_ev_sh_isInj : isInj (@ap _ _ ev_sh z0 z0)
    := cancel_isInj (BG_isGrpd G (sh G) (sh G)) ap_ev_sh_cancel.

  (** Corollary [lemma:center-inc-inj-on-paths]. *)
  Definition center_inc_inj : ismono grpcenterinc
    := ap_isInj_loops (Bf grpcenterinc) (USym_isSet G) ap_ev_sh_isInj.

  (** Lemma [lemma:center-is-subgroup]. *)
  Definition center_is_subgroup : isCovering ev_sh
    := ismono_isCovering grpcenterinc center_inc_inj.

  Definition isCentral (g : USym G) : Type := forall h : USym G, g ⋅ h = h ⋅ g.

  (** Lemma [lemma:center-inc-surj-on-paths]. *)
  Section Surj.
    Context (g : USym G) (cg : isCentral g).

    Local Definition T (x : BGd) (q : x = x) : Type := forall p : sh G = x, p ⋅ g = q ⋅ p.

    Local Definition T_isProp (x : BGd) (q : x = x) : isProp (T x q)
      := Pi_isProp (fun p => BG_isGrpd G _ _ _ _).

    Local Definition tg : T (sh G) g := fun p => (cg p)^.

    Local Definition T_contr_sh : isContr {q : sh G = sh G & T (sh G) q}.
    Proof.
      exists (g; tg). intros [q t].
      refine (path_sigma_prop (T_isProp (sh G)) (u := (g; tg)) (v := (q; t)) _).
      exact (t refl @ trans_1p q).
    Defined.

    Local Definition T_contr : forall x : BGd, isContr {q : x = x & T x q}
      := conn_prop_ind (BG_isConn G) (sh G) (fun x => isContr {q : x = x & T x q}) (fun x => isContr_isProp _) T_contr_sh.

    Definition ghat_fam : forall x : BGd, x = x := fun x => fst (fst (T_contr x)).

    Definition ghat_fam_sh : ghat_fam (sh G) = g
      := ap fst (snd (T_contr (sh G)) (g; tg)).

    Definition ghat : z0 = z0 := pev_equiv^-1 ghat_fam.

    Definition ghat_ev : g = ap ev_sh ghat
      := ghat_fam_sh^ @ (apD10 (eisretr pev_equiv ghat_fam) (sh G))^ @ (ap_ev_sh ghat)^.
  End Surj.

  Definition center_inc_surj (g : USym G) (cg : isCentral g)
    : fiber (@ap _ _ ev_sh z0 z0) g
    := (ghat g cg; ghat_ev g cg).

End Center.

Section AbelianCenter.
  Context `{Univalence} (G : Group).
  Local Notation z0 := (pt (BG (grpcenter G))).

  Definition center_ap_isEquiv_of_isAb (ab : isAb G) : isEquiv (@ap _ _ (ev_sh G) z0 z0)
    := fun g => isProp_inhabited_isContr (ap_ev_sh_isInj G g) (center_inc_surj G g (ab g)).

  Definition isAb_isIso (ab : isAb G) : isIso (grpcenterinc G)
    := snd (conn_isEquiv_iff_point (ev_sh G) (BG_isConn (grpcenter G)) (BG_isConn G) z0)
           (center_ap_isEquiv_of_isAb ab).

  Definition isIso_isAb (i : isIso (grpcenterinc G)) : isAb G.
  Proof.
    intros g h.
    pose (e := fst (conn_isEquiv_iff_point (ev_sh G) (BG_isConn (grpcenter G)) (BG_isConn G) z0) i
               : isEquiv (@ap _ _ (ev_sh G) z0 z0)).
    pose (r := fst (fst (e h))). pose (hrr := snd (fst (e h)) @ ap_ev_sh G r : h = pev G r (sh G)).
    exact (ap (fun t => g ⋅ t) hrr @ center_comm G r g @ ap (fun t => t ⋅ g) hrr^).
  Defined.

  (** Lemma [def:abelian-groups]. *)
  Definition def_abelian_groups : isAb G <-> isIso (grpcenterinc G) := (isAb_isIso, isIso_isAb).

  Definition isCentral_isProp (g : USym G) : isProp (isCentral G g)
    := Pi_isProp (fun h => USym_isSet G _ _).

  Definition center_central (r : USym (grpcenter G)) : isCentral G (ap (ev_sh G) r)
    := fun h => ap (fun t => t ⋅ h) (ap_ev_sh G r) @ (center_comm G r h)^
                @ ap (fun t => h ⋅ t) (ap_ev_sh G r)^.

  Definition center_map (r : USym (grpcenter G)) : {g : USym G & isCentral G g}
    := (ap (ev_sh G) r; center_central r).

  (** The equation after [lemma:center-inc-surj-on-paths]. *)
  Definition center_eqv : USym (grpcenter G) ≃ {g : USym G & isCentral G g}.
  Proof.
    exists center_map.
    assert (j : isInj center_map).
    { refine (cancel_isInj (Sigma_isSet (USym_isSet G)
                (fun g => prop_is_set (isCentral_isProp g))) _).
      intros r r' e. exact (ap_ev_sh_cancel G r r' (ap fst e)). }
    intros [g c]. refine (isProp_inhabited_isContr (j _) _).
    exists (ghat G g c).
    exact (path_sigma_prop isCentral_isProp (u := (g; c)) (v := center_map _) (ghat_ev G g c)).
  Defined.

End AbelianCenter.

(** *** 12.2.2 Universal covering and simple connectedness *)

Section UnivCover.
  Context {A : Type}.

  (** Definition of the universal covering (unlabelled). *)
  Definition univcover (a : A) : Type := {x : A & strunc (a = x)}.

  Definition univcover_ptd (a : A) : Ustar := (univcover a; (a; settrunc refl)).

  Definition univcover_fst (a : A) : univcover_ptd a →* (A; a) := (fst; refl).

  Definition strunc_comp {x y z : A} (χ : strunc (y = z)) (r : strunc (x = y)) : strunc (x = z)
    := strunc_rec strunc_isSet
         (fun q => strunc_rec strunc_isSet (fun p => settrunc (q ⋅ p)) r) χ.

  Definition strunc_comp_trunc {x y z : A} (q : y = z) (p : x = y)
    : strunc_comp (settrunc q) (settrunc p) = settrunc (q ⋅ p) := refl.

  Definition trp_strunc {a x y : A} (p : x = y) (α : strunc (a = x))
    : trp (fun x => strunc (a = x)) p α = strunc_comp (settrunc p) α.
  Proof.
    destruct p. revert α.
    refine (strunc_ind_prop _ (fun _ => strunc_isSet _ _) _). intro t. exact refl.
  Defined.

  (** Equation [eq:id-types-universal-cover]. *)
  Definition univcover_paths_eqv {a : A} (u v : univcover a)
    : (u = v) ≃ {p : fst u = fst v & strunc_comp (settrunc p) (snd u) = snd v}
    := Eqv_of_Equiv
         ((equiv_functor_sigma_id
             (fun p => equiv_concat_l (trp_strunc p (snd u))^ (snd v)))
          oE (equiv_path_sigma _ u v)^-1).

  Definition uc_path (a : A) {x : A} (p : a = x)
    : ((a; settrunc refl) : univcover a) = (x; settrunc p)
    := match p with refl => refl end.

End UnivCover.

(** Simply connected pointed types. *)
Definition isSimplyConn (X : Ustar) : Type := isConn (utype X) × isConn (pt X = pt X).

Definition conn_from_point {A : Type} (a : A) (h : forall x, ptrunc (a = x)) : isConn A
  := (trunc a; fun x y => ptrunc_rec ptrunc_isProp
                 (fun p => ptrunc_rec ptrunc_isProp (fun q => trunc (q ⋅ p⁻¹)) (h y)) (h x)).

Section UnivCoverSC.
  Context `{Univalence} {A : Type} (a : A).

  Definition univcover_isConn : isConn (univcover a).
  Proof.
    refine (conn_from_point (a; settrunc refl) _).
    intros [x α]. revert α.
    refine (strunc_ind_prop _ (fun _ => ptrunc_isProp) _).
    intro p. exact (trunc (uc_path a p)).
  Defined.

  Local Notation u0 := (pt (univcover_ptd a)).

  Definition univcover_loops_eqv : (u0 = u0) ≃ component (a = a) refl.
  Proof.
    refine (Eqv_of_Equiv (_ oE Equiv_of_Eqv (univcover_paths_eqv u0 u0))).
    refine (equiv_functor_sigma_id (fun p => Equiv_of_Eqv _)).
    refine (Eqv_of_props (strunc_isSet _ _) ptrunc_isProp _ _).
    - intro e. refine (Trunc_functor (-1) (fun r => ((trans_1p p)^ @ r)^)
                        ((equiv_path_Tr _ _)^-1 e)).
    - exact (ptrunc_rec (strunc_isSet _ _) (fun s => ap settrunc (trans_1p p @ s^))).
  Defined.

  (** Lemma [lemma:universal-cover-simply-connected]. *)
  Definition univcover_isSimplyConn : isSimplyConn (univcover_ptd a)
    := (univcover_isConn; isConn_Eqv (Eqv_inv univcover_loops_eqv) (component_isConn refl)).

End UnivCoverSC.

(** [fst] is a covering, and the core of the proof of
    [lemma:universal-cover-is-universal]. *)
Definition univcover_fst_covering {A : Type} (a : A)
  : isPtdCovering (univcover_fst a)
  := fun x => is_ntype_Eqv 0 (Eqv_inv (Eqv_inv (fst_fiber_eqv (fun x => strunc (a = x)) x)))
                (strunc_isSet).

Definition univcover_eval_isEquiv `{Funext} {A : Type} (a : A) (P : A -> Type)
  (sP : forall x, isSet (P x))
  : isEquiv (fun k : forall u : univcover a, P (fst u) => k (a; settrunc refl)).
Proof.
  pose (e1 := equiv_inverse (equiv_sig_ind (fun u : univcover a => P (fst u)))).
  pose (tp := fun x => Build_Equiv _ _ (fun (k : strunc (a = x) -> P x) (p : a = x) => k (settrunc p))
                 (isequiv_adjointify _ (strunc_rec (sP x)) (fun k' => refl)
                    (fun k => path_forall _ _
                                (strunc_ind_prop
                                   (fun z => strunc_rec (sP x) (fun p => k (settrunc p)) z = k z)
                                   (fun z => sP x _ _) (fun p => refl))))).
  pose (e2 := equiv_functor_forall_id tp).
  pose (e3 := equiv_inverse (equiv_paths_ind a (fun x _ => P x))).
  exact (snd (Eqv_of_Equiv (e3 oE e2 oE e1))).
Defined.

(** Lemma [lemma:universal-cover-is-universal]. *)
Definition lemma_universal_cover_is_universal_stmt : Type
  := forall (A : Type) (a : A), isUnivCovering (univcover_fst a).

(** *** 12.2.3 Abelian groups and simply connected 2-types *)

Definition is2Type (A : Type) : Type := forall x y : A, isGrpd (x = y).

(** The type of pointed simply connected 2-types. *)
Definition UUsc2 : Type
  := {X : Ustar & isConn (utype X) × (isConn (pt X = pt X) × isGrpd (pt X = pt X))}.

Section BBlarge.
  Context `{Univalence} (G : Group).
  Local Notation BGd := (utype (BG G)).

  (** [BB G :≡ univcover_U(BG)], one universe up (see the footnote). *)
  Definition BBG : Ustar := univcover_ptd (A := Type) BGd.

  Definition uc_isGrpd (u : univcover (A := Type) BGd) : isGrpd (fst u).
  Proof.
    destruct u as [X α]. revert α.
    refine (strunc_ind_prop _ (fun _ => ntype_isProp 1 _) _).
    intro p. destruct p. exact (BG_isGrpd G).
  Defined.

  (** [BB G] is a 2-type, via the canonical equivalence [eq:]
      ([univcover_paths_eqv]) and univalence. *)
  Definition BBG_is2Type : is2Type (utype BBG).
  Proof.
    intros u v.
    refine (is_ntype_Eqv 1 (Eqv_inv (univcover_paths_eqv u v)) _).
    refine (Sigma_ntype 1 _ (fun p => prop_ntype 1 _ (strunc_isSet _ _))).
    exact (is_ntype_Eqv 1 (Eqv_inv (idtoeqv; ua _ _)) (Eqv_isGrpd (uc_isGrpd v))).
  Defined.

  Definition BBG_sc2 : UUsc2
    := (BBG; (fst (univcover_isSimplyConn BGd);
              (snd (univcover_isSimplyConn BGd); BBG_is2Type _ _))).

  Definition comp_idtoeqv (X : Type)
    : component (X = X) refl <~> component (X ≃ X) (idEqv X)
    := equiv_functor_sigma' (Equiv_of_Eqv (idtoeqv; ua X X))
         (fun p => Trunc_functor_equiv (-1) (equiv_ap (Equiv_of_Eqv (idtoeqv; ua X X)) refl p)).

End BBlarge.

(** Equation [eq:horizontal-comp]. *)
Definition horizontal_comp {A : Type} {x y z : A} {p q : x = y} {r s : y = z}
  (g : p = q) (h : r = s)
  : ap (fun t => t ⋅ q) h ⋅ ap (fun t => r ⋅ t) g = ap (fun t => s ⋅ t) g ⋅ ap (fun t => t ⋅ p) h.
Proof. destruct h. exact (trans_1p _)^. Defined.

Local Definition ap_trans_refl_r' {A : Type} {x y : A} {s t : x = y} (ψ : s = t)
  : ap (fun r => r ⋅ refl) ψ = (trans_1p t)⁻¹ ⋅ (ψ ⋅ trans_1p s).
Proof. destruct ψ. exact (trans_pV (trans_1p s))⁻¹. Defined.

(** [Ω(A,a)] is an abelian group (Eckmann-Hilton). *)
Definition loopsG (X : UUsc2) : Group
  := mkgroup ((pt (fst X) = pt (fst X)); (refl; (fst (snd (snd X)); snd (snd (snd X))))).

(** Eckmann-Hilton for [Ω²(A,a)], for any type [A], with [⋅] (the
    library's [eckmann_hilton] uses [@]), by [eq:horizontal-comp]. *)
Definition eckmann_hilton_trans {A : Type} {a : A} (g h : refl a = refl a) : g ⋅ h = h ⋅ g.
Proof.
  pose (Ll := ap_idmap g : ap (fun t => refl ⋅ t) g = g).
  pose (Rr := ap_trans_refl_r' h @ trans_1p h : ap (fun t => t ⋅ refl) h = h).
  exact ((ap011 (fun u v => u ⋅ v) Rr Ll)^ @ horizontal_comp g h
         @ ap011 (fun u v => u ⋅ v) Ll Rr)^.
Defined.

Definition loopsG_isAb (X : UUsc2) : isAb (loopsG X) := fun g h => eckmann_hilton_trans g h.

Section LoopsBB.
  Context `{Univalence} (G : Group) (ab : isAb G).
  Local Notation BGd := (utype (BG G)).

  (** [Ω(BB G) ≃ G] for abelian [G], on classifying types. *)
  Definition BBloops_fun : utype (BG (loopsG (BBG_sc2 G))) -> BGd
    := fun l => ev_sh G (comp_idtoeqv BGd (fst (univcover_loops_eqv BGd) l)).

  Definition BBloops_pEqv : BG (loopsG (BBG_sc2 G)) ≃* BG G.
  Proof.
    refine ((BBloops_fun; refl); _).
    exact (snd (Eqv_of_Equiv (Equiv_of_Eqv (ev_sh G; isAb_isIso G ab)
                 oE comp_idtoeqv BGd oE Equiv_of_Eqv (univcover_loops_eqv BGd)))).
  Defined.
End LoopsBB.

Section LoopspaceAbelian.
  Context `{Univalence} (X : UUsc2).
  Local Notation a := (pt (fst X)).

  (** Equation [eq:loopspace-A-abelian]. *)
  Definition loopspace_A_abelian
    : isEquiv (fun w : component ((a = a) = (a = a)) refl => ptoe (fst w) refl)
    := snd (Eqv_of_Equiv (Equiv_of_Eqv (ev_sh (loopsG X); isAb_isIso _ (loopsG_isAb X))
                          oE comp_idtoeqv (a = a))).
End LoopspaceAbelian.

(** The footnote to [thm:abelian-groups-weq-sc2types]: [BB G] is locally
    [U]-small and connected, hence the image of [pt : 1 → BB G], hence
    essentially [U]-small by replacement ([pri:replacement], via
    [replacement_component]).  [BBG_small] is the [U]-small copy, a pointed
    simply connected 2-type in the universe of [G] ([BBG_small_pEqv]). *)
Definition ap_Eqv {A B : Type} (e : A ≃ B) (x y : A) : (x = y) ≃ (fst e x = fst e y)
  := (ap (fst e); isEquiv_of_IsEquiv _ (H := @isequiv_ap _ _ _ (IsEquiv_of_isEquiv (snd e)) x y)).

Section BBsmall.
  Context `{Univalence} (G : Group).
  Local Notation BGd := (utype (BG G)).
  Local Notation UC := (univcover (A := Type) BGd).

  Definition strunc_BG_essSmall (Y : Type) : essSmall (strunc (BGd = Y))
    := (strunc (BGd ≃ Y); Eqv_of_Equiv (Trunc_functor_equiv 0 (Equiv_of_Eqv (idtoeqv; ua BGd Y)))).

  Definition BBG_locSmall : locSmall UC.
  Proof.
    intros u v. refine (essSmall_Eqv (univcover_paths_eqv u v) _).
    refine (essSmall_Sigma (U_locSmall (fst u) (fst v)) (fun p => _)).
    exact (essSmall_locSmall (strunc_BG_essSmall (fst v)) _ _).
  Defined.

  Definition BBG_essSmall (rep : Replacement) : essSmall UC
    := essSmall_Eqv (Eqv_inv (fst; component_fst_isEquiv (univcover_isConn BGd) (pt (BBG G))))
         (replacement_component rep BBG_locSmall (pt (BBG G))).

  Definition BBG_small (rep : Replacement) : UUsc2
    := let s := BBG_essSmall rep in
       let e := snd s in
       ((fst s; fst e (pt (BBG G)));
        (isConn_Eqv e (univcover_isConn BGd);
         (isConn_Eqv (ap_Eqv e _ _) (snd (univcover_isSimplyConn BGd));
          is_ntype_Eqv 1 (ap_Eqv e _ _) (BBG_is2Type G _ _)))).

  Definition BBG_small_pEqv (rep : Replacement) : BBG G ≃* fst (BBG_small rep)
    := ((fst (snd (BBG_essSmall rep)); refl); snd (snd (BBG_essSmall rep))).

End BBsmall.

(** The map [BB : AbGroup → UUsc2] of the theorem, in one universe. *)
Definition BBab `{Univalence} (rep : Replacement) (G : AbGroup) : UUsc2
  := BBG_small (fst G) rep.

Definition is2Type_Eqv {A B : Type} (e : A ≃ B) (tA : is2Type A) : is2Type B
  := fun x y => is_ntype_Eqv 1 (Eqv_inv (ap_Eqv (Eqv_inv e) x y)) (tA _ _).

Definition BBab_is2Type `{Univalence} (rep : Replacement) (G : AbGroup)
  : is2Type (utype (fst (BBab rep G)))
  := is2Type_Eqv (snd (BBG_essSmall (fst G) rep)) (BBG_is2Type (fst G)).

(** With a replacement instance whose small universe is that of [G], [BB]
    stays in that universe: *)
Definition BBab_same@{a b +} `{Univalence} (rep : Replacement)
  : AbGroup@{a a b} -> UUsc2@{a a b}
  := BBab rep.

(** Theorem [thm:abelian-groups-weq-sc2types], with the book's map [BB]. *)
Definition thm_abelian_groups_weq_sc2types_stmt `{Univalence} : Type
  := forall rep : Replacement, isEquiv (BBab rep).

(** The converse in the proof of [thm:abelian-groups-weq-sc2types]. *)
Definition BB_loops_converse_stmt `{Univalence} : Type
  := forall X : UUsc2, fst X ≃* BBG (loopsG X).

(** *** 12.2.4 Higher deloopings *)

Section Warn.
  Context `{Univalence}.

  (** Definition (Wärn): [X]-torsors and pointed [X]-torsors. *)
  Definition TX (X : Ustar) : Type := {Y : Type & ptrunc Y × (forall y : Y, (Y; y) ≃* X)}.

  Definition TXast (X : Ustar) : Type := {t : TX X & fst t}.

  (** Lemma (Wärn). *)
  Definition warn_delooping (X : Ustar) (c : isContr (TXast X)) (ty : TXast X)
    : loops ((TX X; fst ty) : Ustar) ≃* X.
  Proof.
    destruct ty as [t y].
    pose (C := Build_Contr (TXast X) (t; y) (fun w => (snd c (t; y))^ @ snd c w)).
    pose (E1 := equiv_inverse (@equiv_contr_sigma (TXast X) (fun w => t = fst w) C)
                : (t = t) <~> {w : TXast X & t = fst w}).
    pose (f2 := fun w : {w : TXast X & t = fst w} =>
                  transport (fun u : TX X => fst u) (snd w)^ (snd (fst w))).
    pose (g2 := fun y' : fst t => (((t; y') : TXast X); refl) : {w : TXast X & t = fst w}).
    assert (E2 : IsEquiv f2).
    { refine (isequiv_adjointify f2 g2 (fun _ => refl) _).
      intros [[u y'] e]. change (t = u) in e. destruct e. exact refl. }
    refine (pEqv_comp (((((fun l : t = t => f2 (E1 l)); refl)
                          : loops ((TX X; t) : Ustar) →* ((fst t; y) : Ustar))); _)
                       (snd (snd t) y)).
    exact (snd (Eqv_of_Equiv (Build_Equiv _ _ f2 E2 oE E1))).
  Defined.

End Warn.

(** Exercise [xca:sections-as-dependent-functions]. *)
Definition secfun {A B : Type} (f : A -> B) : Type := {s : B -> A & f ∘ s = id B}.

Definition xca_sections_as_dependent_functions `{Funext} {A B : Type} (f : A -> B)
  : secfun f ≃ (forall b : B, {a : A & b = f a})
  := Eqv_of_Equiv
       (equiv_sig_coind (fun _ => A) (fun b a => b = f a)
        oE equiv_functor_sigma_id
             (fun s => equiv_functor_forall_id (fun b => equiv_path_inverse _ _)
                       oE equiv_apD10 _ _ _)).

(** Lemma [lem:warn-abelian-group]. *)
Definition lem_warn_abelian_group_stmt `{Univalence} : Type
  := forall G : AbGroup, TX (BG (fst G)) ≃ univcover (A := Type) (utype (BG (fst G))).
