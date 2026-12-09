(** * Section 13.1 Rings, abstract and concrete

    Part of Chapter 13 ([fields.tex]); see [Fields.v] for an overview
    of the chapter and [Symmetry.v] for the conventions.

    ** Summary of this formalization

    Subsections 13.1.1 and 13.1.2:
    - Definitions [def:abstractring] and [def:typering]: [DistrLaws]
      ([ring:ldistr-law], [ring:rdistr-law]) and the book's [Σ]-type
      [AbsRing] (the book's [Ring]), with projections [ar_grp],
      [ar_one], [ar_mul], ..., the monoid [ar_monoid], and
      [ar_isNontrivial], [ar_isComm], [AbsCommRing].
    - Exercise [xca:ring-group-abelian] ([xca_ring_group_abelian]),
      following the hint: expand [(a+1)·(b+1)] in two ways and cancel.
    - Definition [def:ringhom] ([AbsRingHom], [AbsRingHom_monoid]).
      Example [exa:ring-Z-polynomials] is [TBD] in the book.
    - Definitions [def:mixring] and [def:typemixring]: [RingProps]
      ([mixring:unit-laws], [mixring:lr-coherence-law],
      [mixring:assoc-law]), [MixRing], [MixCommRing],
      [mr_isNontrivial].  The associativity law [ℓ ∘ r = r ∘ ℓ] is read
      pointwise, [ℓ_g ∘ r_h = r_h ∘ ℓ_g] in [Hom(R,R)].
    - The example of the integers: [ℓ_g = r_g :≡ veG g] (Section 4.4),
      [Z_mixring], [Z_mixcommring], non-trivial since [loop ≠ refl];
      coherence ([Z_coh]) is [g^n = loop^{mn} = h^m] for [g = loop^m],
      [h = loop^n]; associativity follows from coherence via [Znatural]
      since homomorphisms out of [ℤ] are determined by the image of
      [loop] ([Hom_ZZ_path]).
    - Exercise [xca:Rmixring->URabstring] ([xca_Rmixring_URabstring]):
      [USym R] with [abstr(R)] and [g·h :≡ (USym ℓ_g)(h)]; the
      distributive laws are [USymf_comp] (with coherence on the right),
      associativity is the associativity law via [USym_compose]; hence
      [abstr(R)] is abelian ([mr_grp_abelian]).

    Subsection "Move to a better place (Ch. 11 or 2)":
    - [Hpt f g] is the type [H(f,g)] of [con:identity-ptd-maps]; we use
      [ptw_*] in the form of [xca:identity-ptd-maps] ([ptw_star_ind],
      which computes on [refl]) and show it is an equivalence
      ([ptw_ind_eqv], with an explicit inverse [ptw_star_inv]);
      [pmap_path] identifies pointed maps by a pointed homotopy.
    - Definition [def:ptd-homotopy-compo] ([ptw_comp]) and construction
      [con:ptd-homotopy-compo] ([con_ptd_homotopy_compo]).
    - Definition [def:cst-ptd] ([cst_ptd]; [cst_path p] is the path
      [(p, ρ_p)] in [Σ_x (pt_B = x)]); remark [rem:loops-at-ptd-cst]
      ([ptwc : Ω(X →* Y) ≃ (X →* ΩY)]).
    - Construction [con:Id-(B->*A)] ([con_Id_ptd]), exercise
      [xca:ev-section-loopsA] ([rho_r], [i_beta],
      [xca_ev_section_loopsA]), construction [con:ev-section-loopsA]
      ([s_loops], [con_ev_section_loopsA]) and corollary
      [cor:Id-(B->*loopsA)] ([cor_Id_ptd_loops]).
    - Definition [def:O-functor] ([OO], [OO_f], [OO_pt]) and exercise
      [xca:O-functor] ([OO_pid], [OO_pcomp], [OO_pt_ptw]).
    - Remark [rem:pointing-ev]: [evpt : O A →* ΩA], pointed by
      [eps_ev loop].
    - Construction [con:Omega-O]: [con_Omega_O] (via [iota], [iota_gen],
      [iota_coh], as in the book); the equivalence [e] ([e_OmegaO],
      obtained by transport along the paths [OA = ΩA] of the pointed
      equivalences [ev], characterized by [ev_B ∘ e(φ) = φ ∘ ev_A],
      [e_OmegaO_char]) and [O = e ∘ Ω] ([OO_e_loops]).
    - Construction [con:swap-ptd-doms] (implementation [TBD] in the
      book): [swap_fun], via the [Σ]-type [SwapData] of totally
      unpointed maps with both pointings and their coherence, as the
      book suggests; an involution, hence an equivalence
      ([swap_isEquiv]), pointed ([swap_ptd_pt]), with [swap_÷÷] the swap
      of arguments by definition ([swap_divdiv]).
    - Construction [con:ptw-swap-ptd-doms] ([con_ptw_swap_ptd_doms]): by
      [cor:Id-(B->*loopsA)] only the underlying maps are identified,
      using [pw_ap] ([ptw_*] is [ap] of evaluation) and [conj_ap].
    - Exercise [xca:allptd-S1-contractible] (via
      [pmap_conn_set_isContr]) and construction [con:swap-on-paths]
      ([con_swap_on_paths]).

    Example [exa:BZ-BZ-BBZ]: the claim [M ≃ ℤ] (with [m_k ↦ k]), [TBD1]
    ([m_j ∘ dg_k = m_{jk} = dg_k^* ∘ m_j]) and [TBD2]
    ([swap(m_k) = m_{-k}], twice: Avenue 2 and Avenue 3, with
    [swapM :≡ swap_fun] on [M]); see below.

    The unlabeled definitions at the end of the section, for abstract
    rings: [isInvertible], [zero_not_invertible] (via
    [ar_mul_zero_r]), [isField], [isDiscreteField], [isLocalRing],
    [isHeytingField]; "nontrivial commutative ring" is
    [ar_isNontrivial × ar_isComm].

    Lemma [lem:grpHomOK], its core for arbitrary pointed [X], [Y]
    ([grpHom_fun_mult], Section GrpHomOK): [p ↦ Ω(ptw_*(p))] turns path
    composition in [c = c] into pointwise composition in [ΩX → Ω²Y],
    also after postcomposing with a pointed map [ΩY →* B]
    ([grpHom_fun_post]).  The instance [X :≡ BH], [Y :≡ B²G] needs
    [B²G] for abelian [G] ([thm:abelian-groups-weq-sc2types]), which is
    not formalized.

    Not formalized: [rem:grpHomOK] (a TODO in the book), [def:O'] (its
    typing is unclear), [def:AbHomgroup] (see above), and 13.1.3 Concrete rings ([def:ring] with
    [ring:unit-laws], [ring:assoc-law] and [xca:Rconcring->URabstring]
    are [TBD] in the book).

    The example studies [M :≡ S¹ →* (S¹ →* B²ℤ)] and maps [m_k : M].

    The equivalence [M ≃ ℤ] ([M_eqv_Z]), with [B²ℤ :≡ Σ_{X:U} ‖S¹ = X‖₀]
    pointed at [(S¹,|refl|)] ([B2Z]) and [S¹ →* B²ℤ] pointed at the
    constant map [c] ([pmap_ptd]):
    - [M_eqv_loops]: [M ≃ Ω(S¹ →* B²ℤ)] by evaluation at [loop] ([evp];
      this is [ev] of [rem:pointing-ev]).
    - [loops_cst_eqv]: [Ω(S¹ →* B²ℤ) ≃ (S¹ →* ΩB²ℤ)], which is [ptw_*]
      at the constant map ([rem:loops-at-ptd-cst]), implemented directly
      ([lc_eqv], for any pointed [B]) so that a loop [ℓ] goes to
      [(apD10(ap_fst(ℓ)), e)] by definition.
    - [omega2_eqv]: [(S¹ →* ΩB²ℤ) ≃ Ω²B²ℤ], [evp] again.
    - [omega2_B2Z_eqv]: [Ω²B²ℤ ≃ (refl_{S¹} = refl_{S¹})] ([sigma_step]:
      the second component lies in the set [‖S¹ = S¹‖₀])
      [≃ ∏_x (x = x)] ([ua_step]: univalence and function
      extensionality) [≃ (base = base)] ([ev_step]: evaluation at
      [base]) [≃ ℤ] ([wdg]).

    The maps [m_k], for all [k : ℤ]:
    - [kloop k]: the [k]-loop around [id_S¹], pointwise
      [x ↦ ex(x)(loop^k)] ([kloop_pw]), made a 2-loop at [refl_{pt}]
      ([kloop_id], [kloop]); [kloop_pow]: [kloop k = γ^k] with
      [γ :≡ kloop 1] ([gamma]), via [Psi], the composite
      [Ω²B²ℤ → (base = base)] as a single [ap] ([Psi_eq], [Psi_inj]).
    - [dg'_k : S¹ →* ΩB²ℤ] with [dg'_k(base) :≡ refl], [dg'_k(loop) :=
      kloop k], pointed by [refl]; [dg'_k = dg'_1 ∘ dg_k] as pointed maps
      ([dg'_comp]), with [dg_k :≡ dgZ k] ([dgZ_ptd]) the degree [k] map
      for [k : ℤ].
    - [m_k] with [m_k(base) :≡ pt], [m_k(loop) := ptw_*⁻¹(dg'_k)] and
      [(m_k)_pt :≡ refl]; [M_eqv_Z_m]: [M_eqv_Z(m_k) = k].

    [TBD1] (Avenue 1, Section MBilinear): [M] is the type of concrete
    homomorphisms from [ℤ] to [grpHom(ℤ,ℤ)], and multiplying an
    argument by [k] is composing with a homomorphism.
    - [m_k_first]: [m_j ∘ dg_k = m_{jk}]; [m_k_second]:
      [dg_k^* ∘ m_j = m_{jk}], with [dg_k^* :≡ (f ↦ f ∘ dg_k)]
      ([pre_dg]).  In terms of functions of two variables:
      [m_j(z^k)(w) = m_{jk}(z)(w) = m_j(z)(w^k)].
    - Both are computed under [M_eqv_Z], which is [Ω²B²ℤ ≃ ℤ] after
      [Θ ∘ evp] ([Theta]).  [Θ] agrees with [grpHom_fun] at [loop]
      ([Theta_grpHom]), so it preserves composition ([Theta_mult], from
      the core of [lem:grpHomOK]) and powers ([Theta_pow]).  Precomposing
      with [dg_k] takes [evp] to its [k]-th power ([evp_pcomp_dg]), and
      [ptw_*] commutes with precomposition ([ptw_pre], [Theta_pre]);
      finally [kloop(j)^k = kloop(jk)] ([kloop_mul]).

    [TBD2] (Avenue 2): [swap(m_k) = m_{-k}] ([swap_m_k]), by reading off
    the square of the function of two variables [F(z,w) :≡ m(z)(w)] at
    [(loop,loop)].
    - The square [F(p,q)] can be read in two ways, as a path over [p]
      ([reading_z], [apd] of [z ↦ ap_{F(z,-)}(q)]) or over [q]
      ([reading_w], [apd] of [w ↦ ap_{F(-,w)}(p)]), turned into squares
      ([Sq t bo l r :≡ (r ⋅ t = bo ⋅ l)]) by [po_sq].  The sign
      ([reading_w_z]): the two readings are inverse; hence
      ([reading_w_swap]) the reading of [swap2 F] is the inverse of that
      of [F].
    - For loops whose sides are identified with [refl] ([eP], [eQ]),
      [loops_reading] is a 2-loop ([sq_2loop]); [loops_reading_swap]:
      swapping the arguments inverts it; [loops_reading_indep]: it does
      not depend on [eP], [eQ] (conjugation, and 2-loops commute by
      Eckmann-Hilton).
    - [reading_lc] (any pointed [B]): for [m :≡ evp⁻¹(ℓ)] the reading of
      [F] at [(loop,loop)] is [evp] of [lc_eqv(ℓ)], i.e. what [M_eqv_Z]
      reads off ([reading_w_fun], [const_reading]); [reading_m_k]: for
      [m_k] ([F_k], [eP_k], [eQ_k]) it is [kloop k].
    - [swapM]: [swap] of [con:swap-ptd-doms] ([swap_fun]) for [M]; its
      function of two variables is [swap2] of that of [m] ([swapM_fun],
      by definition).
    - [M_eqv_Z_swap]: [M_eqv_Z(swap(m_k)) = -k].  Readings are transported
      along identifications of functions ([loops_reading_trp]), here along
      a loop at [pt] in [B²ℤ], which changes nothing since [B²ℤ] is simply
      connected ([B2Z_loop_merely_refl], [omega2_trp]); then
      [loops_reading_swap], [reading_m_k] and [kloop(-k) = (kloop k)⁻¹]
      ([kloop_neg], from [loopexp_neg]); the part after [reading_lc] is
      [reading_swap_F_k].
    - [swap_m_k]: since [M_eqv_Z] is an equivalence ([M_inj]).

    [TBD2], Avenue 3, the exclusion step: [swap(m_1) ≠ m_1]
    ([swapM_m_1_ne]), even for the underlying functions of two variables
    ([swap2_F_1_ne]).  More generally, [swap2(F_k) = F_k] implies
    [k = -k] ([swap2_F_k_fixed], [swapM_m_k_fixed]): the filler [kloop k]
    of the square of [F_k] would be identified with its inverse, up to
    transport ([reading_swap_F_k]); and [1 ≠ -1] ([one_ne_minus_one]).

    [TBD2], Avenue 3, complete (Section Avenue3): [swap_m_k_av3], without
    computing [M_eqv_Z] on [swap(m_k)].  With [swap(m_1) = m_j]
    ([swap_j], [swap_m_1]): [swap] is natural ([swapM_nat], via
    [pre_eqinv]: [ptw_*] commutes with precomposition), so by [TBD1]
    [swap(m_k) = m_{jk}] ([swap_lin]); [swap] is an involution
    ([swap_swap] of [con:swap-ptd-doms]), so [j² = 1] ([swap_j_sq]) and
    [j = ±1] ([swap_j_pm]); the exclusion step gives [j = -1]
    ([swap_j_neg]). *)

From HoTT Require Import
  Basics Types.Sigma Types.Prod Types.Equiv Types.Bool Types.Universe
  Types.Forall Types.Paths Cubical.DPath Truncations.Core
  Truncations.SeparatedTrunc Universes.TruncType Colimits.Quotient
  Spaces.Nat.Core Spaces.Nat.Factorial Spaces.Nat.Division
  Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite
  Spaces.List.Core Spaces.Int Spaces.Circle.
From SymmetryBook Require Export FinGroups.FinGroups.

Local Open Scope uf_scope.

(** ** 13.1 Rings, abstract and concrete *)

(** *** 13.1.1 Abstract rings *)

(** Definition [def:abstractring]: the distributive laws
    [DistrLaws(R,·,+)], parts [ring:ldistr-law] and [ring:rdistr-law]. *)
Definition DistrLaws (R : Type) (μ plus : R -> R -> R) : Type
  := (forall a b c : R, μ a (plus b c) = plus (μ a b) (μ a c))
     × (forall a b c : R, μ (plus a b) c = plus (μ a c) (μ b c)).

(** Definitions [def:abstractring] and [def:typering]: the type of
    abstract rings, as the book's iterated [Σ]-type (the book writes
    [Ring]; we write [AbsRing], keeping [Ring] for the concrete notion
    of [def:ring]). *)
Definition AbsRing : Type
  := {G : AbsGroup & {e : ag_S G & {μ : ag_S G -> ag_S G -> ag_S G &
       MonoidLaws (ag_S G) e μ × DistrLaws (ag_S G) μ (ag_mul G)}}}.

Section AbsRingData.

  Context (R : AbsRing).

  (** The (additive) group [(R,0,+,-)] and the (multiplicative) monoid
      [(R,1,·)] of [R]. *)
  Definition ar_grp : AbsGroup := fst R.
  Definition ar_S : Type := ag_S ar_grp.
  Definition ar_zero : ar_S := ag_e ar_grp.
  Definition ar_add : ar_S -> ar_S -> ar_S := ag_mul ar_grp.
  Definition ar_neg : ar_S -> ar_S := ag_inv ar_grp.
  Definition ar_one : ar_S := fst (snd R).
  Definition ar_mul : ar_S -> ar_S -> ar_S := fst (snd (snd R)).
  Definition ar_mlaws : MonoidLaws ar_S ar_one ar_mul := fst (snd (snd (snd R))).
  Definition ar_ldistr : forall a b c, ar_mul a (ar_add b c) = ar_add (ar_mul a b) (ar_mul a c)
    := fst (snd (snd (snd (snd R)))).
  Definition ar_rdistr : forall a b c, ar_mul (ar_add a b) c = ar_add (ar_mul a c) (ar_mul b c)
    := snd (snd (snd (snd (snd R)))).

  Definition ar_monoid : Monoid
    := {| mo_S := ar_S; mo_isSet := ag_isSet ar_grp; mo_e := ar_one; mo_mul := ar_mul;
          mo_runit := fun g => fst (fst (snd ar_mlaws) g);
          mo_lunit := fun g => snd (fst (snd ar_mlaws) g);
          mo_assoc := snd (snd ar_mlaws) |}.

  (** Non-trivial and commutative abstract rings. *)
  Definition ar_isNontrivial : Type := ar_zero ≠ ar_one.

  Definition ar_isComm : Type := forall a b : ar_S, ar_mul a b = ar_mul b a.

  (** Exercise [xca:ring-group-abelian], following the hint: expanding
      [(a+1)·(b+1)] with the left distributive law first gives
      [(a·b + b) + (a + 1)], with the right one first
      [(a·b + a) + (b + 1)]; cancel [a·b] and [1]. *)
  Definition xca_ring_group_abelian : ag_isAb ar_grp.
  Proof.
    intros a b.
    pose (one := ar_one). pose (mu := ar_mul).
    pose (l1 := fun g => snd (fst (snd ar_mlaws) g) : mu one g = g).
    pose (r1 := fun g => fst (fst (snd ar_mlaws) g) : mu g one = g).
    assert (E : ar_add (ar_add (mu a b) b) (ar_add a one)
                = ar_add (ar_add (mu a b) a) (ar_add b one)).
    { refine ((ap011 ar_add (ar_rdistr a one b @ ap (ar_add (mu a b)) (l1 b))
                 (r1 (ar_add a one)))^ @ _).
      refine ((ar_ldistr (ar_add a one) b one)^ @ _).
      refine (ar_rdistr a one (ar_add b one) @ _).
      exact (ap011 ar_add (ar_ldistr a b one @ ap (ar_add (mu a b)) (r1 a))
               (l1 (ar_add b one))). }
    pose (re := fun x y => ap (ar_add (mu a b)) (ag_assoc ar_grp x y one)^
                           @ ag_assoc ar_grp (mu a b) x (ar_add y one)).
    apply (ag_cancel_r ar_grp one).
    apply (ag_cancel_l ar_grp (mu a b)).
    exact (re a b @ E^ @ (re b a)^).
  Defined.

End AbsRingData.

(** The type of commutative abstract rings ([def:typering]). *)
Definition AbsCommRing : Type := {R : AbsRing & ar_isComm R}.

(** Definition [def:ringhom]: an abstract homomorphism of the additive
    groups that is a monoid homomorphism of the multiplicative monoids. *)
Definition AbsRingHom (R S : AbsRing) : Type
  := {f : absHom (ar_grp R) (ar_grp S) &
       (fst f (ar_one R) = ar_one S)
       × forall a b, fst f (ar_mul R a b) = ar_mul S (fst f a) (fst f b)}.

Definition AbsRingHom_monoid (R S : AbsRing) (f : AbsRingHom R S)
  : MonoidHom (ar_monoid R) (ar_monoid S)
  := (fst (fst f); snd f).

(** Example [exa:ring-Z-polynomials] is [TBD] in the book. *)

(** *** 13.1.2 Mixed rings *)

Section MixedRings.

  Context `{Funext}.

  (** Definition [def:mixring]: the laws [RingProps(R,1_R,ℓ,r)]
      ([mixring:unit-laws], [mixring:lr-coherence-law],
      [mixring:assoc-law]).  The associativity law [ℓ ∘ r = r ∘ ℓ] is
      read pointwise: [ℓ_g ∘ r_h = r_h ∘ ℓ_g] for all [g, h], expressing
      [g·(x·h) = (g·x)·h]. *)
  Definition RingProps (R : Group) (one : USym R) (l r : USym R -> Hom R R) : Type
    := ((l one = idG R) × (r one = idG R))
       × (forall g h : USym R, USymf (l g) h = USymf (r h) g)
       × (forall g h : USym R, compG (l g) (r h) = compG (r h) (l g)).

  (** Definition [def:typemixring]: the type of mixed rings. *)
  Definition MixRing : Type
    := {R : Group & {one : USym R & {l : USym R -> Hom R R & {r : USym R -> Hom R R &
         RingProps R one l r}}}}.

  Definition MixCommRing : Type
    := {R : Group & {one : USym R & {l : USym R -> Hom R R & {r : USym R -> Hom R R &
         RingProps R one l r × (l = r)}}}}.

  Definition mr_isNontrivial (R : MixRing) : Type := fst (snd R) ≠ refl.

  Section MixRingData.

    Context (R : MixRing).

    Local Notation G := (fst R).
    Local Notation one := (fst (snd R)).
    Local Notation l := (fst (snd (snd R))).
    Local Notation r := (fst (snd (snd (snd R)))).
    Definition mr_props : RingProps G one l r := snd (snd (snd (snd R))).

    (** [g·h :≡ (USym ℓ_g)(h)], which is [(USym r_h)(g)] by coherence. *)
    Definition mr_mul (g h : USym G) : USym G := USymf (l g) h.

    Definition USymf_idG (K : Group) (g : USym K) : USymf (idG K) g = g
      := trans_1p _ @ ap_idmap g.

    (** Exercise [xca:Rmixring->URabstring]: [USym R] is an abstract ring
        with additive group [abstr(R)] and multiplicative monoid
        [(USym R, 1_R, ·)]. *)
    Definition mr_mlaws : MonoidLaws (USym G) one mr_mul.
    Proof.
      refine (USym_isSet G; ((fun g => (_; _)); _)).
      - refine (snd (fst mr_props) g one @ _).
        refine (ap (fun f => USymf f g) (snd (fst (fst mr_props))) @ _).
        exact (USymf_idG G g).
      - refine (ap (fun f => USymf f g) (fst (fst (fst mr_props))) @ _).
        exact (USymf_idG G g).
      - intros g1 g2 g3. unfold mr_mul.
        refine (ap (USymf (l g1)) (snd (fst mr_props) g2 g3) @ _).
        refine ((ap10 (USym_compose (r g3) (l g1)) g2)^ @ _).
        refine (ap (fun f => USymf f g2) (snd mr_props g1 g3) @ _).
        refine (ap10 (USym_compose (l g1) (r g3)) g2 @ _).
        exact (snd (fst mr_props) _ g3)^.
    Defined.

    Definition mr_distr : DistrLaws (USym G) mr_mul (ag_mul (abstr G)).
    Proof.
      split.
      - intros a b c. exact (USymf_comp (l a) c b).
      - intros a b c. unfold mr_mul.
        refine (snd (fst mr_props) _ c @ _).
        refine (USymf_comp (r c) b a @ _).
        exact (ap011 (fun x y => x ⋅ y) (snd (fst mr_props) a c)^ (snd (fst mr_props) b c)^).
    Defined.

    Definition xca_Rmixring_URabstring : AbsRing
      := (abstr G; (one; (mr_mul; (mr_mlaws; mr_distr)))).

    (** As in [xca:ring-group-abelian], the group [R] is abelian. *)
    Definition mr_grp_abelian : ag_isAb (abstr G)
      := xca_ring_group_abelian xca_Rmixring_URabstring.

  End MixRingData.

End MixedRings.

(** The example after [def:mixring]: the integers as a mixed ring, with
    [1_ℤ :≡ loop] and [ℓ_g = r_g] classified by [Bℓ_g(base) :≡ base],
    [Bℓ_g(loop) := g], pointed by [refl] ([veG] of Section 4.4). *)
Section IntMixRing.

  Context `{Univalence}.

  Definition Z_ell (g : USym ZZ) : Hom ZZ ZZ := veG ZZ g.

  Definition Hom_ZZ_path {K : Group} (f f' : Hom ZZ K)
    (e : fst (Hom_ZZ_eqv K) f = fst (Hom_ZZ_eqv K) f') : f = f'
    := (eqinv_l (snd (Hom_ZZ_eqv K)) f)^ @ ap (eqinv (snd (Hom_ZZ_eqv K))) e
       @ eqinv_l (snd (Hom_ZZ_eqv K)) f'.

  Definition Z_ell_loop (g : USym ZZ) : fst (Hom_ZZ_eqv ZZ) (Z_ell g) = g
    := trans_1p _ @ S1_rec_loop _ _ _.

  (** [ap_{Bℓ_g}(loop^n) = g^n]. *)
  Definition Z_ell_ap (g : USym ZZ) (n : Int)
    : USymf (Z_ell g) (loopexp loop n) = loopexp g n
    := trans_1p _ @ ap_loopexp _ loop n @ ap (fun s => loopexp s n) (S1_rec_loop _ _ _).

  Definition Z_coh (g h : USym ZZ) : USymf (Z_ell g) h = USymf (Z_ell h) g.
  Proof.
    rewrite <- (loopZ_wdg g), <- (loopZ_wdg h). unfold loopZ.
    refine (Z_ell_ap _ _ @ loopexp_mul loop _ _ @ _).
    refine (ap (loopexp loop) (int_mul_comm _ _) @ _).
    exact (Z_ell_ap _ _ @ loopexp_mul loop _ _)^.
  Defined.

  Definition Z_props : RingProps ZZ loop Z_ell Z_ell.
  Proof.
    pose (u := Hom_ZZ_path (Z_ell loop) (idG ZZ)
                 (Z_ell_loop loop @ (trans_1p _ @ ap_idmap loop)^)).
    refine (((u; u); Z_coh); _).
    intros g h. apply Hom_ZZ_path.
    refine (Znatural _ _ _ _ @ _ @ (Znatural _ _ _ _)^).
    refine (ap (USymf (Z_ell g)) (Z_ell_loop h) @ _).
    exact (Z_coh g h @ ap (USymf (Z_ell h)) (Z_ell_loop g)^).
  Defined.

  Definition Z_mixring : MixRing := (ZZ; (loop; (Z_ell; (Z_ell; Z_props)))).

  Definition Z_mixcommring : MixCommRing
    := (ZZ; (loop; (Z_ell; (Z_ell; (Z_props; refl))))).

  Definition Z_mixring_nontrivial : mr_isNontrivial Z_mixring := loop_ne_refl.

End IntMixRing.


(** *** Subsection "Move to a better place (Ch. 11 or 2)": pointed
    homotopies, [Ω] and [O] *)

(** [X →* Y] pointed at the constant map [(cst_{pt}, refl)]. *)
Definition pmap_ptd (X Y : Ustar) : Ustar
  := ((X →* Y); ((fun _ => pt Y); refl)).

Section PtdHomotopies.

  Context `{Funext} {X Y : Ustar}.

  (** The type [H(f,g)] of [con:identity-ptd-maps]. *)
  Definition Hpt (f g : X →* Y) : Type
    := {h : forall x, fst f x = fst g x & h (pt X) ⋅ snd f = snd g}.

  (** [ptw_*], as in exercise [xca:identity-ptd-maps], by induction
      ([ptw_star_ind]), computes on [refl].  It is an equivalence, with
      the explicit inverse [ptw_star_inv] (function extensionality, then
      induction on the identification of the functions and on the
      coherence); both round trips are by induction.  With the explicit
      inverse, [eqinv] of this equivalence reduces in a few steps. *)
  Local Definition ptw_inv_aux {f0 g0 : utype X -> utype Y} {fp : pt Y = f0 (pt X)}
    {gp : pt Y = g0 (pt X)} (p : f0 = g0) (c : apD10 p (pt X) ⋅ fp = gp)
    : ((f0; fp) : X →* Y) = (g0; gp).
  Proof. destruct p. destruct c. exact refl. Defined.

  Local Definition ptw_coh_fun (f g : X →* Y) (H : forall x, fst f x = fst g x)
    : pt Y = fst g (pt X)
    := H (pt X) ⋅ snd f.

  Definition ptw_star_inv {f g : X →* Y} (v : Hpt f g) : f = g
    := ptw_inv_aux (fp := snd f) (gp := snd g) (path_forall _ _ (fst v))
         (ap (ptw_coh_fun f g) (eisretr apD10 (fst v)) @ snd v).

  Local Definition ptw_inv_aux_shift {f0 g0 : utype X -> utype Y} {fp : pt Y = f0 (pt X)}
    {gp : pt Y = g0 (pt X)} {p p' : f0 = g0} (s : p' = p) (c : apD10 p (pt X) ⋅ fp = gp)
    : ptw_inv_aux (fp := fp) p' (ap (fun H : forall x, f0 x = g0 x => H (pt X) ⋅ fp) (ap apD10 s) @ c)
      = ptw_inv_aux p c.
  Proof. destruct s. exact (ap (ptw_inv_aux _) (concat_1p c)). Defined.

  Definition ptw_star_inv_ind {f g : X →* Y} (e : f = g) : ptw_star_inv (ptw_star_ind e) = e.
  Proof.
    destruct e. destruct f as [f0 fp].
    unfold ptw_star_inv, ptw_star_ind. cbn [fst snd].
    refine (_ @ ptw_inv_aux_shift (fp := fp) (eissect apD10 (refl f0)) refl @ _).
    - apply (ap (fun r => ptw_inv_aux (fp := fp) (path_forall f0 f0 (fun x => refl)) (r @ refl))).
      exact (ap (ap (fun H : forall x, f0 x = f0 x => H (pt X) ⋅ fp)) (eisadj apD10 (refl f0))).
    - exact refl.
  Defined.

  Local Definition ptw_ind_aux {f0 g0 : utype X -> utype Y} {fp : pt Y = f0 (pt X)}
    {gp : pt Y = g0 (pt X)} (p : f0 = g0) (c : apD10 p (pt X) ⋅ fp = gp)
    : ptw_star_ind (ptw_inv_aux p c) = ((apD10 p; c) : Hpt (f0; fp) (g0; gp)).
  Proof. destruct p. destruct c. exact refl. Defined.

  Local Definition hpt_shift {f g : X →* Y} {h h' : forall x, fst f x = fst g x}
    (s : h' = h) (c : h (pt X) ⋅ snd f = snd g)
    : ((h'; ap (ptw_coh_fun f g) s @ c) : Hpt f g) = (h; c).
  Proof. destruct s. exact (ap (fun c' => (h'; c') : Hpt f g) (concat_1p c)). Defined.

  Definition ptw_star_ind_inv {f g : X →* Y} (v : Hpt f g) : ptw_star_ind (ptw_star_inv v) = v
    := ptw_ind_aux (fp := snd f) (gp := snd g) _ _
       @ hpt_shift (eisretr apD10 (fst v)) (snd v).

  Definition ptw_star_ind_isEquiv (f g : X →* Y) : isEquiv (@ptw_star_ind X Y f g)
    := iso_to_isEquiv ptw_star_ind ptw_star_inv ptw_star_inv_ind ptw_star_ind_inv.

  Definition ptw_ind_eqv (f g : X →* Y) : (f = g) ≃ Hpt f g
    := (ptw_star_ind; ptw_star_ind_isEquiv f g).

  (** Identifying pointed maps by a pointed homotopy. *)
  Definition pmap_path {f g : X →* Y} (h : forall x, fst f x = fst g x)
    (c : h (pt X) ⋅ snd f = snd g) : f = g
    := eqinv (snd (ptw_ind_eqv f g)) (h; c).

  (** Definition [def:ptd-homotopy-compo]: pointwise composition
      [k' ·_ptw k :≡ (x ↦ k'(x) · k(x), k'_pt · ap_{k'(pt) · -}(k_pt))]
      (with the associativity of path composition made explicit). *)
  Definition ptw_comp {f g h : X →* Y} (k : Hpt f g) (k' : Hpt g h) : Hpt f h
    := ((fun x => fst k' x ⋅ fst k x);
        snd k' ⋅ (ap (fun u => fst k' (pt X) ⋅ u) (snd k)
                  ⋅ (trans_assoc (snd f) (fst k (pt X)) (fst k' (pt X)))⁻¹)).

  (** Construction [con:ptd-homotopy-compo]: [ptw_*(qp) = ptw_*(q) ·_ptw
      ptw_*(p)], by induction on [q] and [p]. *)
  Definition con_ptd_homotopy_compo {f g h : X →* Y} (p : f = g) (q : g = h)
    : ptw_star_ind (q ⋅ p) = ptw_comp (ptw_star_ind p) (ptw_star_ind q).
  Proof. destruct q, p. exact refl. Defined.

End PtdHomotopies.

(** Definition [def:cst-ptd]: the pointed constant map [cst_*^A(b,p) :≡
    (cst_b, p)]. *)
Definition cst_ptd (A : Ustar) {B : Ustar} (w : {x : utype B & pt B = x}) : A →* B
  := ((fun _ => fst w); snd w).

(** The path [(p, ρ_p) : (b, refl) = (b', p)] in [Σ_x (pt_B = x)], by
    induction on [p]. *)
Definition cst_path {B : Type} {b b' : B} (p : b = b')
  : ((b; refl) : {x : B & b = x}) = (b'; p)
  := match p with refl => refl end.

(** Remark [rem:loops-at-ptd-cst]: the variant [ptw_* : Ω(X →* Y) ≃
    (X →* ΩY)], replacing [h(pt_X) · refl = refl] by [refl = h(pt_X)]
    (laws of symmetry and right unit). *)
Definition ptwc `{Funext} (X Y : Ustar)
  : (pt (pmap_ptd X Y) = pt (pmap_ptd X Y)) ≃ (X →* loops Y).
Proof.
  refine (Eqv_comp (ptw_ind_eqv _ _) _).
  exact (tot (fun h => fst (Eqv_comp (eq_l_eqv (trans_1p (h (pt X)))) symm_eqv));
         tot_isEquiv _ (fun h => snd (Eqv_comp (eq_l_eqv (trans_1p (h (pt X)))) symm_eqv))).
Defined.

(** Construction [con:Id-(B->*A)]: given a section [s] of
    [ev : (id_A = id_A) → (pt_A = pt_A)], an identification of the
    underlying maps of [f, f' : B →* A] gives one of [f] and [f'];
    by induction on [f_÷ = f'_÷] and on [f_pt], with
    [h(b) :≡ ptw(s(r))(f(b))] for [r :≡ f'_pt · f_pt⁻¹]. *)
Definition con_Id_ptd `{Funext} (A : Ustar)
  (s : (pt A = pt A) -> (id (utype A) = id (utype A)))
  (sec : forall p, ptw (s p) (pt A) = p)
  (B : Ustar) (f f' : B →* A) (e : fst f = fst f') : f = f'.
Proof.
  destruct A as [A a], f as [f fp], f' as [f' fp']. cbn in *. destruct e.
  revert s sec fp'. revert a fp. refine (paths_ind_r _ _ _). intros s sec fp'.
  refine (@pmap_path _ B (_; _) ((f; refl) : B →* (A; _)) ((f; fp') : B →* (A; _))
            (fun b => ptw (s (fp' ⋅ refl⁻¹)) (f b)) _).
  exact (trans_1p _ @ sec _ @ trans_1p fp').
Defined.

(** Exercise [xca:ev-section-loopsA]: [ρ_q : q · refl = q] and
    [i(β) : ap_{- · refl}(β) = β · ρ_p], by induction; hence
    [ap_{- · refl}(α) = α] for [α : refl = refl]. *)
Section EvSection.

  Context {A : Type} {a : A}.

  Definition rho_r {x : A} (q : a = x) : q ⋅ refl = q := trans_1p q.

  Definition i_beta {p : a = a} (β : p = refl)
    : ap (fun x => x ⋅ refl) β = β ⋅ rho_r p.
  Proof. revert p β. refine (paths_ind_r _ _ _). exact refl. Defined.

  Definition xca_ev_section_loopsA (α : refl a = refl a)
    : ap (fun x => x ⋅ refl) α = α
    := i_beta α @ trans_1p α.

End EvSection.

(** Construction [con:ev-section-loopsA]: [ev : (id_{ΩA} = id_{ΩA}) →
    (rfl = rfl)], [i ↦ ptw(i)(rfl)], has the section
    [α ↦ ptw⁻¹(p ↦ ap_{- · p}(α))]. *)
Section EvSectionLoops.

  Context `{Funext} (A : Ustar).

  Definition ev_loops (i : id (pt A = pt A) = id (pt A = pt A)) : refl (pt A) = refl (pt A)
    := ptw i refl.

  Definition s_loops (α : refl (pt A) = refl (pt A)) : id (pt A = pt A) = id (pt A = pt A)
    := ptw_inv (fun p => ap (fun x => x ⋅ p) α).

  Definition con_ev_section_loopsA (α : refl (pt A) = refl (pt A))
    : ev_loops (s_loops α) = α
    := ptw (eqinv_r (funext (id _) (id _)) (fun p => ap (fun x => x ⋅ p) α)) refl
       @ xca_ev_section_loopsA α.

End EvSectionLoops.

(** Corollary [cor:Id-(B->*loopsA)]. *)
Definition cor_Id_ptd_loops `{Funext} (A B : Ustar) (f f' : B →* loops A)
  (e : fst f = fst f') : f = f'
  := con_Id_ptd (loops A) (s_loops A) (con_ev_section_loopsA A) B f f' e.

(** Definition [def:O-functor]: [O A :≡ (S¹ →* A)], and [O(f)] is
    composition with [f], pointed by [ap_{cst_*}(f_pt, ρ_{f_pt})]
    ([cst_path]); [O(f)_pt ≡ refl] when [f_pt ≡ refl]. *)
Definition OO (A : Ustar) : Ustar := pmap_ptd S1star A.

Definition OO_pt {A B : Ustar} (f : A →* B)
  : pt (OO B) = pcomp f (pt (OO A))
  := ap (cst_ptd S1star) (cst_path (snd f)).

Definition OO_f {A B : Ustar} (f : A →* B) : OO A →* OO B
  := ((fun g => pcomp f g); OO_pt f).

(** Exercise [xca:O-functor]: [O] preserves identities and composition,
    and [O(f)_pt = ptw_*⁻¹(cst_{f_pt}, ρ_{f_pt})]. *)
Section OFunctor.

  Context `{Funext}.

  Definition OO_pid (A : Ustar) : OO_f (pid A) = pid (OO A)
    := @pmap_path _ (OO A) (OO A) (OO_f (pid A)) (pid (OO A))
         (fun g : S1star →* A => pcomp_pid_l g) refl.

  Definition OO_pcomp {A B C : Ustar} (g : B →* C) (f : A →* B)
    : OO_f (pcomp g f) = pcomp (OO_f g) (OO_f f).
  Proof.
    refine (@pmap_path _ (OO A) (OO C) (OO_f (pcomp g f)) (pcomp (OO_f g) (OO_f f))
              (fun h : S1star →* A => (pcomp_assoc g f h)^) _).
    destruct g as [g gp], f as [f fp].
    destruct A as [A a], B as [B b], C as [C c]. cbn in *.
    revert c gp. refine (paths_ind_r _ _ _).
    revert b fp. refine (paths_ind_r _ _ _).
    exact refl.
  Defined.

  Definition OO_pt_ptw {A B : Ustar} (f : A →* B)
    : OO_pt f = eqinv (snd (ptw_ind_eqv (pt (OO B)) (pcomp f (pt (OO A)))))
                  ((fun _ => snd f); rho_r (snd f)).
  Proof.
    refine ((eqinv_l (snd (ptw_ind_eqv _ _)) (OO_pt f))^ @ _).
    apply (ap (eqinv (snd (ptw_ind_eqv _ _)))).
    destruct A as [A a], B as [B b], f as [f fp]. cbn in *.
    revert b fp. refine (paths_ind_r _ _ _). exact refl.
  Defined.

End OFunctor.

(** Remark [rem:pointing-ev]: [ev_A : (S¹ →* A) → ΩA] is pointed by
    [ε_A(loop)], with [ε_A(p) : refl = cst_{pt}(p) · refl] defined by
    induction on [p] (here with [evp]'s form of [Ω(f)(loop)]). *)
Definition eps_ev (A : Ustar) {z : S1} (p : base = z)
  : refl (pt A) = (refl (pt A))⁻¹ ⋅ (ap (fun _ : S1 => pt A) p ⋅ refl)
  := match p with refl => refl end.

Definition evpt (A : Ustar) : OO A →* loops A
  := (evp (pt A); eps_ev A loop).

(** Exercise [xca:allptd-S1-contractible]. *)
Definition pmap_conn_set_isContr `{Funext} {X S : Ustar} (cX : isConn (utype X))
  (sS : isSet (utype S)) : isContr (X →* S).
Proof.
  refine (((fun _ => pt S); refl); _). intro f.
  refine (@pmap_path _ X S (((fun _ => pt S); refl) : X →* S) f (fun x => ptrunc_rec (sS _ _) (fun p => ap (fst f) p ⋅ snd f)
                                (snd cX (pt X) x)) _).
  exact (sS _ _ _ _).
Defined.

Definition xca_allptd_S1_contractible `{Funext} (X Y Z : Ustar)
  (cX : isConn (utype X)) (cY : isConn (utype Y)) (gZ : isGrpd (utype Z))
  : isContr (X →* pmap_ptd Y Z)
  := @pmap_conn_set_isContr _ X (pmap_ptd Y Z) cX (pmap_isSet (X := Y) (Y := Z) cY gZ).

(** Construction [con:swap-on-paths]: for [g(b)(a) :≡ f(a)(b)] and
    [q : b = b'], [f(-)(q) = ptw(g(q))], by induction on [q]. *)
Definition con_swap_on_paths {A B C : Type} (f : A -> B -> C) {b b' : B} (q : b = b')
  : (fun a => ap (f a) q) = ptw (ap (fun b a => f a b) q).
Proof. destruct q. exact refl. Defined.

(** [ι(f,p,g)], by induction on [g]. *)
Definition iota {A B : Type} (f : A -> B) (p : S1 -> A) {z : S1} (g : base = z)
  : ap f (ap p g ⋅ refl) ⋅ refl = ap (fun x => f (p x)) g ⋅ refl
  := match g with refl => refl end.

Definition iota_gen {A B : Type} (f : A -> B) (a : A) (p : S1 -> A) (pp : a = p base)
  : loops_fun (((f; refl) : (A; a) →* (B; f a))) (evp a (p; pp))
    = evp (f a) (pcomp ((f; refl) : (A; a) →* (B; f a)) ((p; pp) : S1star →* (A; a))).
Proof. revert a pp. refine (paths_ind_r _ _ _). exact (iota f p loop). Defined.

Definition iota_coh {A B : Type} (f : A -> B) (a : A) {z : S1} (g : base = z)
  : iota f (fun _ : S1 => a) g
    ⋅ (ap (loops_fun (((f; refl) : (A; a) →* (B; f a)))) (eps_ev (A; a) g) ⋅ refl)
    = eps_ev (B; f a) g
  := match g with refl => refl end.

(** Construction [con:Omega-O]: [Ω(f) ∘ ev_A = ev_B ∘ O(f)] as pointed
    maps.  The underlying maps are identified at [(p, p_pt)] by
    [i(f,f_pt)(p,p_pt)], by induction on [p_pt] and [f_pt], reducing to
    [ι(f,p,loop)]; the triangle for the pointing paths becomes, after
    generalizing [loop] to [g : base = z], a reflexivity triangle at
    [g ≡ refl] ([iota_coh]). *)
Definition con_Omega_O `{Funext} {A B : Ustar} (f : A →* B)
  : pcomp (loops_map f) (evpt A) = pcomp (evpt B) (OO_f f).
Proof.
  destruct f as [f fp], A as [A a], B as [B b]. cbn in *.
  revert b fp. refine (paths_ind_r _ _ _).
  refine (@pmap_path _ (OO (A; a)) (loops (B; f a))
            (pcomp (loops_map ((f; refl) : (A; a) →* (B; f a))) (evpt (A; a)))
            (pcomp (evpt (B; f a)) (OO_f ((f; refl) : (A; a) →* (B; f a))))
            (fun p => iota_gen f a (fst p) (snd p)) _).
  exact (iota_coh f a loop).
Defined.

(** The second part of [con:Omega-O]: the equivalence [e :≡ ev_B⁻¹ ∘ (- ∘
    ev_A) : (ΩA →* ΩB) ≃ (OA →* OB)] and [O = e ∘ Ω].  We obtain [e] by
    transport along the paths [OA = ΩA] given by the pointed
    equivalences [ev] (univalence, [path_to_pEqv_isEquiv]), so that it is
    an equivalence by construction; it is characterized by
    [ev_B ∘ e(φ) = φ ∘ ev_A] ([e_OmegaO_char]), and [O = e ∘ Ω]
    ([OO_e_loops]) follows from the first part. *)
Section EqvOmegaO.

  Context `{Univalence}.

  Definition pmap_tr {X X' Y Y' : Ustar} (p : X = X') (q : Y = Y') (φ : X →* Y) : X' →* Y'
    := match p, q with refl, refl => φ end.

  Definition pmap_tr_isEquiv {X X' Y Y' : Ustar} (p : X = X') (q : Y = Y')
    : isEquiv (pmap_tr p q).
  Proof.
    refine (iso_to_isEquiv _ (pmap_tr p^ q^) _ _); intro φ; destruct p, q; exact refl.
  Defined.

  Local Notation pE p := (fst (path_to_pEqv p)).

  Definition pmap_tr_char {X X' Y Y' : Ustar} (p : X = X') (q : Y = Y') (φ : X →* Y)
    : pcomp (pE q) φ = pcomp (pmap_tr p q φ) (pE p).
  Proof. destruct p, q. exact (pcomp_pid_l φ). Defined.

  Definition pmap_tr_from {X X' Y Y' : Ustar} (p : X = X') (q : Y = Y') (φ : X →* Y)
    (ψ : X' →* Y') (r : pcomp (pE q) φ = pcomp ψ (pE p)) : pmap_tr p q φ = ψ.
  Proof. destruct p, q. exact ((pcomp_pid_l φ)^ @ r). Defined.

  (** [ev_A] as a pointed equivalence, and the corresponding path. *)
  Definition evpEqv (A : Ustar) : OO A ≃* loops A := (evpt A; evp_isEquiv (pt A)).

  Definition evPath (A : Ustar) : OO A = loops A
    := eqinv (path_to_pEqv_isEquiv (OO A) (loops A)) (evpEqv A).

  Definition evPath_pE (A : Ustar) : pE (evPath A) = evpt A
    := ap fst (eqinv_r (path_to_pEqv_isEquiv (OO A) (loops A)) (evpEqv A)).

  (** The equivalence [e : (ΩA →* ΩB) ≃ (OA →* OB)], characterized by
      [ev_B ∘ e(φ) = φ ∘ ev_A], that is, [e(φ) = ev_B⁻¹ ∘ φ ∘ ev_A]. *)
  Definition e_OmegaO (A B : Ustar) : (loops A →* loops B) ≃ (OO A →* OO B)
    := Eqv_inv (pmap_tr (evPath A) (evPath B); pmap_tr_isEquiv _ _).

  Definition e_OmegaO_char (A B : Ustar) (φ : loops A →* loops B)
    : pcomp (evpt B) (fst (e_OmegaO A B) φ) = pcomp φ (evpt A).
  Proof.
    refine (ap (fun k => pcomp k _) (evPath_pE B)^ @ _).
    refine (pmap_tr_char (evPath A) (evPath B) _ @ _).
    refine (ap (fun k => pcomp k _)
              (eqinv_r (pmap_tr_isEquiv (evPath A) (evPath B)) φ) @ _).
    exact (ap (pcomp φ) (evPath_pE A)).
  Defined.

  (** [O = e ∘ Ω]. *)
  Definition OO_e_loops (A B : Ustar)
    : (fun f : A →* B => OO_f f) = (fun f => fst (e_OmegaO A B) (loops_map f)).
  Proof.
    apply path_forall. intro f.
    refine ((eqinv_l (pmap_tr_isEquiv (evPath A) (evPath B)) (OO_f f))^ @ _).
    apply (ap (eqinv (pmap_tr_isEquiv (evPath A) (evPath B)))).
    apply pmap_tr_from.
    refine (ap (fun k => pcomp k _) (evPath_pE B) @ _).
    refine ((con_Omega_O f)^ @ _).
    exact (ap (pcomp _) (evPath_pE A))^.
  Defined.

End EqvOmegaO.

(** Construction [con:swap-ptd-doms] (its implementation is [TBD] in the
    book; we follow the book's hint).  [X →* (Y →* Z)] is equivalent to
    the type [SwapData X Y] of totally unpointed maps [F : X → Y → Z]
    with pointings [e2(x) : pt_Z = F(x,pt_Y)] (from the values) and
    [e1(y) : pt_Z = F(pt_X,y)] (from [f_pt], via [ptw_*]) and the
    coherence [e1(pt_Y) = e2(pt_X)] ([sd_fw], [sd_bw], [sd_retr],
    [sd_sec]).  Swapping the arguments and the two pointings, and
    inverting the coherence, is an involution of these data
    ([sd_sigma]); [swap] is the composite, an equivalence since it is
    an involution ([swap_swap], [swap_isEquiv]), pointed by
    [swap_ptd_pt], and [swap_÷÷] is the swap of the arguments by
    definition ([swap_divdiv]). *)
Section SwapPtdDoms.

  Context `{Funext} (Z : Ustar).

  (** Totally unpointed maps with the additional structure: both
      pointings and their coherence at [(pt_X, pt_Y)]. *)
  Definition SwapData (X Y : Ustar) : Type
    := {F : utype X -> utype Y -> utype Z &
        {e2 : forall x, pt Z = F x (pt Y) &
        {e1 : forall y, pt Z = F (pt X) y & e1 (pt Y) = e2 (pt X)}}}.

  Definition sd_fw {X Y : Ustar} (f : X →* pmap_ptd Y Z) : SwapData X Y
    := ((fun x y => fst (fst f x) y);
        ((fun x => snd (fst f x));
         (fst (ptw_star_ind (snd f)); (trans_1p _)^ @ snd (ptw_star_ind (snd f))))).

  Definition sd_bw {X Y : Ustar} (d : SwapData X Y) : X →* pmap_ptd Y Z
    := ((fun x => ((fst d x; fst (snd d) x) : Y →* Z));
        eqinv (snd (ptw_ind_eqv (pt (pmap_ptd Y Z)) ((fst d (pt X); fst (snd d) (pt X)) : Y →* Z)))
          (fst (snd (snd d)); trans_1p _ @ snd (snd (snd d)))).

  Definition sd_retr {X Y : Ustar} (f : X →* pmap_ptd Y Z) : sd_bw (sd_fw f) = f.
  Proof.
    destruct f as [g gp]. unfold sd_fw, sd_bw.
    apply (ap (fun q => ((g; q) : X →* pmap_ptd Y Z))).
    refine (_ @ eqinv_l (snd (ptw_ind_eqv _ _)) gp).
    apply (ap (eqinv (snd (ptw_ind_eqv _ _)))).
    refine (ap (fun c => (fst (ptw_star_ind gp); c)) _).
    exact (concat_p_Vp _ _).
  Defined.

  Definition sd_sec {X Y : Ustar} (d : SwapData X Y) : sd_fw (sd_bw d) = d.
  Proof.
    destruct d as [F [e2 [e1 c]]].
    pose (E := ptw_ind_eqv (pt (pmap_ptd Y Z)) ((F (pt X); e2 (pt X)) : Y →* Z)).
    pose (v := (e1; trans_1p _ @ c) : Hpt (pt (pmap_ptd Y Z)) ((F (pt X); e2 (pt X)) : Y →* Z)).
    pose (r := eqinv_r (snd E) v).
    change ((((fun x y => F x y); (e2; (fst (ptw_star_ind (eqinv (snd E) v));
              (trans_1p _)^ @ snd (ptw_star_ind (eqinv (snd E) v))))) : SwapData X Y)
            = (F; (e2; (e1; c)))).
    clearbody r. revert r. generalize (eqinv (snd E) v). intros w r.
    change (ptw_star_ind w = v) in r.
    refine (ap (fun k : Hpt (pt (pmap_ptd Y Z)) ((F (pt X); e2 (pt X)) : Y →* Z)
                => (((fun x y => F x y); (e2; (fst k; (trans_1p (fst k (pt Y)))^ @ snd k)))
                    : SwapData X Y)) r @ _).
    exact (ap (fun c' => (F; (e2; (e1; c'))) : SwapData X Y) (concat_V_pp _ _)).
  Defined.

  Definition sd_sigma {X Y : Ustar} (d : SwapData X Y) : SwapData Y X
    := ((fun y x => fst d x y); (fst (snd (snd d)); (fst (snd d); (snd (snd (snd d)))^))).

  Definition sd_sigma_sigma {X Y : Ustar} (d : SwapData X Y) : sd_sigma (sd_sigma d) = d
    := ap (fun c => (fst d; (fst (snd d); (fst (snd (snd d)); c)))) (inv_V _).

  (** Construction [con:swap-ptd-doms]. *)
  Definition swap_fun (X Y : Ustar) (f : X →* pmap_ptd Y Z) : Y →* pmap_ptd X Z
    := sd_bw (sd_sigma (sd_fw f)).

  Definition swap_swap (X Y : Ustar) (f : X →* pmap_ptd Y Z) : swap_fun Y X (swap_fun X Y f) = f
    := ap (fun d => sd_bw (sd_sigma d)) (sd_sec _) @ ap sd_bw (sd_sigma_sigma _) @ sd_retr f.

  Definition swap_isEquiv (X Y : Ustar) : isEquiv (swap_fun X Y)
    := iso_to_isEquiv _ (swap_fun Y X) (swap_swap X Y) (swap_swap Y X).

  Definition swap_ptd_pt (X Y : Ustar)
    : pt (pmap_ptd Y (pmap_ptd X Z)) = swap_fun X Y (pt (pmap_ptd X (pmap_ptd Y Z)))
    := ap (fun q => (((fun y => pt (pmap_ptd X Z)) : utype Y -> (X →* Z)); q)
                      : Y →* pmap_ptd X Z)
          (eqinv_l (snd (ptw_ind_eqv (pt (pmap_ptd X Z)) (pt (pmap_ptd X Z)))) refl)^.

  (** [swap_÷÷] is the swapping of arguments, by definition. *)
  Definition swap_divdiv (X Y : Ustar) (f : X →* pmap_ptd Y Z)
    : (fun y x => fst (fst (swap_fun X Y f) y) x) = (fun y x => fst (fst f x) y)
    := refl.

End SwapPtdDoms.

(** The first component of [ptw_*] is [ap] of evaluation. *)
Definition pw_ap {X Y : Ustar} {f g : X →* Y} (e : f = g) (x : utype X)
  : fst (ptw_star_ind e) x = ap (fun k : X →* Y => fst k x) e
  := match e with refl => refl end.

Definition conj_ap {P Q : Type} (h : P -> Q) {a b : P} (s : a = b) (l : b = b)
  : ap h (s⁻¹ ⋅ (l ⋅ s)) = (ap h s)⁻¹ ⋅ (ap h l ⋅ ap h s).
Proof. revert l. destruct s. intro l. exact (ap (ap h) (trans_1p l) @ (trans_1p (ap h l))^). Defined.

(** Construction [con:ptw-swap-ptd-doms]: [ev ∘ swap(-) = ptw_* ∘ ev] on
    [S¹ →* (X →* Y)]; by [cor:Id-(B->*loopsA)] only the underlying maps
    need to be identified, and at [x] both are the conjugate of
    [ap_{z ↦ f(z)(x)}(loop)] by [f'_pt(x)]. *)
Definition con_ptw_swap_ptd_doms `{Funext} (X Y : Ustar)
  : (fun f : S1star →* pmap_ptd X Y => pcomp (evpt Y) (swap_fun Y S1star X f))
    = (fun f => fst (ptwc X Y) (evp _ f)).
Proof.
  apply path_forall. intro f.
  apply (cor_Id_ptd_loops Y X).
  apply path_forall. intro x.
  pose (evx := fun k : X →* Y => fst k x).
  refine (_ @ (pw_ap (evp _ f) x)^).
  refine (_ @ (conj_ap evx (snd f) (ap (fst f) loop))^).
  refine (_ @ ap (fun u => (ap evx (snd f))⁻¹ ⋅ (u ⋅ ap evx (snd f)))
              (ap_compose (fst f) evx loop)).
  exact (ap (fun e => e⁻¹ ⋅ (ap (fun z => fst (fst f z) x) loop ⋅ e)) (pw_ap (snd f) x)).
Defined.

(** *** Example [exa:BZ-BZ-BBZ], [TBD2]: the sign of [swap] *)

(** A path over [p] in the family [x ↦ (u(x) = v(x))] is a square with
    sides [ap_u(p)] and [ap_v(p)]; defined by induction on [p]. *)
Definition po_sq {X Y : Type} {u v : X -> Y} {x x' : X} (p : x = x')
  {α : u x = v x} {β : u x' = v x'}
  : PathOver (fun x => u x = v x) p α β -> (ap v p ⋅ α = β ⋅ ap u p).
Proof.
  destruct p. intro r. exact ((trans_1p β)⁻¹ ⋅ r).
Defined.

Section SquareReadings.

  Context {A B C : Type} (F : A -> B -> C).

  (** The z-outer reading of the square [F(p,q)]. *)
  Definition reading_z {a a' : A} (p : a = a') {b b' : B} (q : b = b')
    : ap (fun z => F z b') p ⋅ ap (F a) q = ap (F a') q ⋅ ap (fun z => F z b) p
    := po_sq (u := fun z => F z b) (v := fun z => F z b') p
             (apd (fun z => ap (F z) q) p).

  (** The w-outer reading of the square [F(p,q)]. *)
  Definition reading_w {a a' : A} (p : a = a') {b b' : B} (q : b = b')
    : ap (F a') q ⋅ ap (fun z => F z b) p = ap (fun z => F z b') p ⋅ ap (F a) q
    := po_sq (u := F a) (v := F a') q
             (apd (fun w => ap (fun z => F z w) p) q).

  (** The sign: the two readings are inverse to each other. *)
  Definition reading_w_z {a a' : A} (p : a = a') {b b' : B} (q : b = b')
    : reading_w p q = (reading_z p q)⁻¹.
  Proof. destruct p, q. exact refl. Defined.

End SquareReadings.

(** Swapping the arguments of a function of two variables. *)
Definition swap2 {A B C : Type} (F : A -> B -> C) : B -> A -> C
  := fun w z => F z w.

(** The w-outer reading of [swap2 F] is the z-outer reading of [F]. *)
Definition reading_w_swap_jdeq {A B C : Type} (F : A -> B -> C)
  {a a' : A} (p : a = a') {b b' : B} (q : b = b')
  : reading_w (swap2 F) q p = reading_z F p q
  := refl.

Definition reading_w_swap {A B C : Type} (F : A -> B -> C)
  {a a' : A} (p : a = a') {b b' : B} (q : b = b')
  : reading_w (swap2 F) q p = (reading_w F p q)⁻¹
  := (symm_symm (reading_z F p q) ⋅ ap symm (reading_w_z F p q))⁻¹.

(** *** Squares and their pasting

    A square with top [t], bottom [bo], left [l] and right [r] is an
    identification [r ⋅ t = bo ⋅ l]; [reading_w F p q] is a square with
    [t :≡ ap_{F(-,b)}(p)], [bo :≡ ap_{F(-,b')}(p)], [l :≡ ap_{F(a,-)}(q)]
    and [r :≡ ap_{F(a',-)}(q)]. *)
Section Squares.

  Context {C : Type}.

  Definition Sq {c00 c10 c01 c11 : C} (t : c00 = c10) (bo : c01 = c11)
    (l : c00 = c01) (r : c10 = c11) : Type
    := r ⋅ t = bo ⋅ l.

  (** Changing the sides of a square along identifications. *)
  Definition Sq_sides {c00 c10 c01 c11 : C}
    {t t' : c00 = c10} {bo bo' : c01 = c11} {l l' : c00 = c01} {r r' : c10 = c11}
    (φt : t = t') (φb : bo = bo') (φl : l = l') (φr : r = r')
    : Sq t bo l r -> Sq t' bo' l' r'.
  Proof. destruct φt, φb, φl, φr. exact (id _). Defined.

  (** A square of loops at [c] whose sides are identified with [refl] is
      a 2-loop at [c]. *)
  Definition sq_2loop {c : C} {t bo l r : c = c}
    (et : refl = t) (eb : refl = bo) (el : refl = l) (er : refl = r)
    : Sq t bo l r -> (refl c = refl c).
  Proof. destruct et, eb, el, er. exact (id _). Defined.

  (** Transposing a square of loops inverts its 2-loop. *)
  Definition sq_2loop_inv {c : C} {t bo l r : c = c}
    (et : refl = t) (eb : refl = bo) (el : refl = l) (er : refl = r)
    (s : Sq t bo l r)
    : sq_2loop el er et eb s⁻¹ = (sq_2loop et eb el er s)⁻¹.
  Proof. destruct et, eb, el, er. exact refl. Defined.

  Definition sq_2loop_sides {c : C} {t t' bo bo' l l' r r' : c = c}
    (φt : t = t') (φb : bo = bo') (φl : l = l') (φr : r = r')
    (et : refl = t) (eb : refl = bo) (el : refl = l) (er : refl = r)
    (s : Sq t bo l r)
    : sq_2loop (φt ⋅ et) (φb ⋅ eb) (φl ⋅ el) (φr ⋅ er) (Sq_sides φt φb φl φr s)
      = sq_2loop et eb el er s.
  Proof. destruct φt, φb, φl, φr. exact refl. Defined.

End Squares.

(** *** Loops: the readings as 2-loops

    For loops [p] at [a] and [q] at [b], with the sides [ap_{F(-,b)}(p)]
    and [ap_{F(a,-)}(q)] identified with [refl], the w-outer reading is
    a 2-loop at [F(a,b)]; swapping the arguments of [F] inverts it. *)
Section LoopReadings.

  Context {A B C : Type} (F : A -> B -> C) {a : A} {b : B}.

  Definition loops_reading (p : a = a) (q : b = b)
    (eP : refl = ap (fun z => F z b) p) (eQ : refl = ap (F a) q)
    : refl (F a b) = refl (F a b)
    := sq_2loop eP eP eQ eQ (reading_w F p q).

End LoopReadings.

(** Swapping the arguments inverts the 2-loop. *)
Definition loops_reading_swap {A B C : Type} (F : A -> B -> C) {a : A} {b : B}
  (p : a = a) (q : b = b)
  (eP : refl = ap (fun z => F z b) p) (eQ : refl = ap (F a) q)
  : loops_reading (swap2 F) q p eQ eP = (loops_reading F p q eP eQ)⁻¹.
Proof.
  unfold loops_reading.
  refine (_ ⋅ ap (sq_2loop eQ eQ eP eP) (reading_w_swap F p q)).
  exact (sq_2loop_inv eP eP eQ eQ (reading_w F p q)).
Defined.

(** *** Independence of the side identifications

    The 2-loop of a square of loops does not depend on how its sides are
    identified with [refl]: changing them conjugates it, and 2-loops
    commute (Eckmann-Hilton). *)
Section Independence.

  Context {C : Type} {c : C}.

  Local Definition sq_2loop_conj {t l : c = c} (e : refl = t) (f : refl = l)
    (s : Sq t t l l)
    : sq_2loop e e f f s
      = (ap011 (fun x y : c = c => y ⋅ x) f e)⁻¹
        ⋅ (s ⋅ ap011 (fun x y : c = c => y ⋅ x) e f).
  Proof. destruct e, f. exact (trans_1p s)⁻¹. Defined.

  Local Definition ap011_split {x x' y y' : c = c} (α : x = x') (β : y = y')
    : ap011 (fun x y : c = c => y ⋅ x) α β
      = ap (fun x => y ⋅ x) α @ ap (fun y => y ⋅ x') β.
  Proof. destruct α, β. exact refl. Defined.

  Local Definition ap_trans_refl {y y' : c = c} (β : y = y')
    : ap (fun z : c = c => z ⋅ refl) β = trans_1p y @ β @ (trans_1p y')^.
  Proof. destruct β. exact (whiskerR (concat_p1 _) _ @ concat_pV _)^. Defined.

  Local Definition ap011_2loops (α β : refl c = refl c :> (c = c))
    : ap011 (fun x y : c = c => y ⋅ x) α β = α @ β.
  Proof.
    refine (ap011_split α β @ _).
    refine (ap (fun u => u @ _) (ap_idmap α) @ _).
    exact (ap (fun u => α @ u) (ap_trans_refl β @ concat_p1 _ @ concat_1p _)).
  Defined.

  Definition sq_2loop_2loops (e f : refl c = refl c :> (c = c))
    (s : Sq (refl c) (refl c) (refl c) (refl c))
    : sq_2loop e e f f s = s.
  Proof.
    refine (sq_2loop_conj e f s @ _).
    refine (trans_is_concat _ _ @ _).
    refine (ap (fun u => u @ _) (trans_is_concat _ _) @ _).
    refine (ap (fun u => (_ @ s) @ u^) (ap011_2loops f e @ eckmann_hilton f e) @ _).
    refine (ap (fun u => (u @ s) @ _) (ap011_2loops e f) @ _).
    refine (ap (fun u => u @ _) (eckmann_hilton _ s) @ _).
    exact (concat_pp_V _ _).
  Defined.

  Definition sq_2loop_indep {t l : c = c} (e e' : refl = t) (f f' : refl = l)
    (s : Sq t t l l)
    : sq_2loop e e f f s = sq_2loop e' e' f' f' s.
  Proof. destruct e, f. exact (sq_2loop_2loops e' f' s)^. Defined.

End Independence.

Definition loops_reading_indep {A B C : Type} (F : A -> B -> C) {a : A} {b : B}
  (p : a = a) (q : b = b)
  (eP eP' : refl = ap (fun z => F z b) p) (eQ eQ' : refl = ap (F a) q)
  : loops_reading F p q eP eQ = loops_reading F p q eP' eQ'
  := sq_2loop_indep _ _ _ _ _.

(** The degree [k] map for all [k : ℤ] ([dg] of [def:dgm-map] is
    [dgZ ∘ ι₊] by definition). *)
Definition dgZ `{Univalence} (k : ℤ) : S1 -> S1 := S1_rec S1 base (loopZ k).

Definition dgZ_loop `{Univalence} (k : ℤ) : ap (dgZ k) loop = loopexp loop (toInt k)
  := S1_rec_loop S1 base (loopZ k).

(** *** The w-outer reading of a map [m : S¹ →* (S¹ →* B)]

    For a loop [ℓ] at the constant pointed map, and [m :≡ evp⁻¹(ℓ)]
    (so [m(base) :≡ cst], [m(loop) = ℓ], [m_pt :≡ refl]), the w-outer
    reading of [F(z,w) :≡ m(z)(w)] at [(loop,loop)] is [evp] of the
    pointed map [S¹ →* ΩB] corresponding to [ℓ]. *)


(** The w-outer reading of [G(p,q)] in terms of a path [φ] of functions
    identified with [ap_G(p)]. *)
Definition beta_w {A B C : Type} (G : A -> B -> C) {a a' : A} (p : a = a')
  {φ : G a = G a'} (θ : ap G p = φ) (w : B)
  : apD10 φ w = ap (fun z => G z w) p.
Proof. destruct θ, p. exact refl. Defined.

Definition reading_w_fun {A B C : Type} (G : A -> B -> C) {a a' : A}
  (p : a = a') {φ : G a = G a'} (θ : ap G p = φ) {b b' : B} (q : b = b')
  : reading_w G p q
    = Sq_sides (beta_w G p θ b) (beta_w G p θ b') refl refl
        (po_sq (u := G a) (v := G a') q (apd (apD10 φ) q)).
Proof. destruct θ, p, q. exact refl. Defined.

Local Definition sq_2loop_t1 {C : Type} {c : C} {t : c = c} (et : refl = t)
  (s : Sq t refl refl refl) : sq_2loop et refl refl refl s = s ⋅ et.
Proof. destruct et. exact (trans_1p s)⁻¹. Defined.

(** For a constant function the reading of a homotopy [h] is [ap_h],
    conjugated by the identifications of its ends with [refl]. *)
Definition const_reading {B C : Type} (c0 : C) (h : B -> c0 = c0)
  {b b' : B} (q : b = b') (et : refl = h b) (eb : refl = h b')
  : sq_2loop et eb (ap_const q c0)⁻¹ (ap_const q c0)⁻¹
      (po_sq (u := fun _ => c0) (v := fun _ => c0) q (apd h q))
    = eb⁻¹ ⋅ (ap h q ⋅ et).
Proof.
  destruct q. cbn. revert et eb. generalize (h b). intros t et eb.
  destruct eb. exact (sq_2loop_t1 et refl).
Defined.

Section PtdReading.

  Context `{Funext} (B : Ustar).

  Local Notation c := (pt (pmap_ptd S1star B)).

  Local Definition trp_pt_eqv {f g : S1 -> utype B} (φ : f = g)
    (u : pt B = f base) (v : pt B = g base)
    : (transport (fun f => pt B = f base) φ u = v) <~> (v = apD10 φ base ⋅ u).
  Proof. destruct φ. exact (equiv_path_inverse _ _). Defined.

  (** [ptw_*] at the constant map, directly: a loop [ℓ] at [c] goes to
      [(apD10(ap_fst(ℓ)), e)] with [e : refl = apD10(ap_fst(ℓ))(base)]. *)
  Definition lc_eqv : (c = c) ≃ (S1star →* loops B).
  Proof.
    apply Eqv_of_Equiv.
    refine (equiv_compose' _ (equiv_path_sigma _ c c)^-1).
    refine (equiv_functor_sigma' (equiv_apD10 _ _ _) _).
    intro φ. cbn.
    exact (equiv_compose' (equiv_concat_r (trans_1p _) _) (trp_pt_eqv φ refl refl)).
  Defined.

  Definition F_of (ℓ : c = c) : S1 -> S1 -> utype B
    := fun z w => fst (S1_rec _ c ℓ z) w.

  Definition theta_of (ℓ : c = c)
    : ap (fun z => fst (S1_rec _ c ℓ z)) loop = ap fst ℓ
    := ap_compose (S1_rec _ c ℓ) fst loop @ ap (ap fst) (S1_rec_loop _ c ℓ).

  Definition eP_of (ℓ : c = c) : refl = ap (fun z => F_of ℓ z base) loop
    := beta_w (fun z => fst (S1_rec _ c ℓ z)) loop (theta_of ℓ) base
       ⋅ snd (fst lc_eqv ℓ).

  Definition eQ_of (ℓ : c = c) : refl = ap (F_of ℓ base) loop
    := (ap_const loop (pt B))⁻¹.

  (** The w-outer reading of [F_of ℓ] at [(loop,loop)] is [evp] of the
      pointed map corresponding to [ℓ]. *)
  Definition reading_lc (ℓ : c = c)
    : loops_reading (F_of ℓ) loop loop (eP_of ℓ) (eQ_of ℓ)
      = evp _ (fst lc_eqv ℓ).
  Proof.
    unfold loops_reading.
    refine (ap (sq_2loop _ _ _ _)
              (reading_w_fun (fun z => fst (S1_rec _ c ℓ z)) loop (theta_of ℓ) loop) @ _).
    refine (sq_2loop_sides _ _ refl refl _ _ _ _ _ @ _).
    exact (const_reading (pt B) (apD10 (ap fst ℓ)) loop _ _).
  Defined.

End PtdReading.

(** The equivalence [M ≃ ℤ] of Example [exa:BZ-BZ-BBZ]. *)
Section MEqvZ.

  Context `{Univalence}.

  (** [B²ℤ :≡ Σ_{X:U} ‖S¹ = X‖₀], pointed at [(S¹,|refl|)]. *)
  Definition B2Z : Ustar := ({X : Type & Tr 0 (S1 = X)}; (S1; tr refl)).

  Definition M : Type := S1star →* pmap_ptd S1star B2Z.

  (** Evaluation at [loop] ([evp], [cor:circle-loopspace]). *)
  Definition M_eqv_loops
    : M ≃ (pt (pmap_ptd S1star B2Z) = pt (pmap_ptd S1star B2Z))
    := (evp _; evp_isEquiv _).

  (** [ptw_*] ([con:identity-ptd-maps]) at the constant map, as
      [lc_eqv]. *)
  Definition loops_cst_eqv
    : (pt (pmap_ptd S1star B2Z) = pt (pmap_ptd S1star B2Z))
      ≃ (S1star →* loops B2Z)
    := lc_eqv B2Z.

  Definition omega2_eqv
    : (S1star →* loops B2Z) ≃ (refl (pt B2Z) = refl (pt B2Z))
    := (evp _; evp_isEquiv _).

  (** [Ω²B²ℤ ≃ (refl_{S¹} = refl_{S¹})]: the second component of a
      loop at [pt] is a path in the set [‖S¹ = S¹‖₀]. *)
  Definition sigma_step : (refl (pt B2Z) = refl (pt B2Z)) ≃ (refl S1 = refl S1).
  Proof.
    apply Eqv_of_Equiv.
    refine (equiv_compose' (equiv_path_sigma_hprop
      (P := fun p : S1 = S1 => transport (fun X => Tr 0 (S1 = X)) p (tr refl) = tr refl)
      (refl; refl) (refl; refl))^-1 _).
    exact (equiv_ap (equiv_path_sigma _ (pt B2Z) (pt B2Z))^-1 refl refl).
  Defined.

  (** [(refl_{S¹} = refl_{S¹}) ≃ (id_{S¹} = id_{S¹})]: univalence, and
      that [equiv_fun] is an embedding. *)
  Definition ua0_step : (refl S1 = refl S1) ≃ ((fun x : S1 => x) = (fun x => x)).
  Proof.
    apply Eqv_of_Equiv.
    refine (equiv_compose' (Build_Equiv _ _ (ap (x := equiv_path S1 S1 refl)
              (y := equiv_path S1 S1 refl) (@equiv_fun S1 S1)) _) _).
    exact (equiv_ap (equiv_equiv_path S1 S1) refl refl).
  Defined.

  (** [(id_{S¹} = id_{S¹}) ≃ ∏_x (x = x)]: function extensionality. *)
  Definition funext_step : ((fun x : S1 => x) = (fun x => x)) ≃ (forall x : S1, x = x)
    := Eqv_of_Equiv (equiv_path_forall (fun x : S1 => x) (fun x => x))^-1.

  Definition ua_step : (refl S1 = refl S1) ≃ (forall x : S1, x = x)
    := Eqv_comp ua0_step funext_step.

  (** [∏_x (x = x) ≃ (base = base)]: evaluation at [base]
      ([xca:(S1->S1)_(f)-eqv-S1]). *)
  Definition ev_step : (forall x : S1, x = x) ≃ (base = base)
    := Eqv_of_Equiv (Build_Equiv _ _ _ (ev_base_S1_isEquiv idmap)).

  Definition omega2_B2Z_eqv : (refl (pt B2Z) = refl (pt B2Z)) ≃ ℤ
    := Eqv_comp sigma_step (Eqv_comp ua_step (Eqv_comp ev_step wdg)).

  Definition M_eqv_Z : M ≃ ℤ
    := Eqv_comp M_eqv_loops
         (Eqv_comp loops_cst_eqv (Eqv_comp omega2_eqv omega2_B2Z_eqv)).

  (** The maps [m_k : M] of the example, for [k : ℤ].  First the
      [k]-loop around [id_S¹]: pointwise it is [x ↦ ex(x)(loop^k)]
      ([ext_base_S1], the rotation extending [loop^k]); by function
      extensionality and univalence it is a 2-loop at [refl_{S¹}], and
      hence at [refl_{pt}] in [B²ℤ] (the truncated component being a
      set). *)
  Definition kloop_pw (k : ℤ) : forall x : S1, x = x
    := ext_base_S1 idmap (loopZ k).

  Definition kloop_id (k : ℤ) : refl S1 = refl S1
    := eqinv (snd ua_step) (kloop_pw k).

  Definition kloop (k : ℤ) : refl (pt B2Z) = refl (pt B2Z)
    := eqinv (snd sigma_step) (kloop_id k).

  (** [dg'_k : S¹ →* ΩB²ℤ], with [dg'_k(base) :≡ refl_{pt}],
      [dg'_k(loop) := kloop k], pointed by reflexivity. *)
  Definition dg'_k (k : ℤ) : S1star →* loops B2Z := evp_inv _ (kloop k).

  (** [m_k(base) :≡ pt], [m_k(loop) := ptw_*⁻¹(dg'_k)] (with the
      pointing condition of [dg'_k] turned around as in
      [loops_cst_eqv]), [(m_k)_pt :≡ refl]. *)
  Definition m_k (k : ℤ) : M := evp_inv _ (eqinv (snd loops_cst_eqv) (dg'_k k)).

  Definition evp_evp_inv {A : Type} (a : A) (l : a = a) : evp a (evp_inv a l) = l
    := trans_1p _ @ S1_rec_loop A a l.

  Definition omega2_kloop (k : ℤ) : fst omega2_B2Z_eqv (kloop k) = k.
  Proof.
    change (fst wdg (fst ev_step (fst ua_step (fst sigma_step
              (eqinv (snd sigma_step) (kloop_id k))))) = k).
    refine (ap (fun x => fst wdg (fst ev_step (fst ua_step x)))
              (eqinv_r (snd sigma_step) _) @ _).
    refine (ap (fun x => fst wdg (fst ev_step x)) (eqinv_r (snd ua_step) _) @ _).
    exact (wdg_loopZ k).
  Defined.

  (** [M_eqv_Z] sends [m_k] to [k]. *)
  Definition M_eqv_Z_m (k : ℤ) : fst M_eqv_Z (m_k k) = k.
  Proof.
    change (fst omega2_B2Z_eqv (fst omega2_eqv (fst loops_cst_eqv
              (evp _ (evp_inv _ (eqinv (snd loops_cst_eqv) (dg'_k k)))))) = k).
    refine (ap (fun l => fst omega2_B2Z_eqv (fst omega2_eqv (fst loops_cst_eqv l)))
              (evp_evp_inv _ _) @ _).
    refine (ap (fun d => fst omega2_B2Z_eqv (fst omega2_eqv d))
              (eqinv_r (snd loops_cst_eqv) _) @ _).
    refine (ap (fst omega2_B2Z_eqv) (evp_evp_inv _ _) @ _).
    exact (omega2_kloop k).
  Defined.

  (** The w-outer reading of [m_k] (pointing paths forgotten,
      [F(z,w) :≡ m_k(z)(w)]) at [(loop,loop)] is the [k]-loop around
      [id_S¹], with the sides identified with [refl] by [eP_of] (from
      the pointing of [dg'_k]) and [eQ_of] ([ap] of a constant). *)
  Definition ell_k (k : ℤ) : pt (pmap_ptd S1star B2Z) = pt (pmap_ptd S1star B2Z)
    := eqinv (snd loops_cst_eqv) (dg'_k k).

  Definition reading_m_k (k : ℤ)
    : loops_reading (fun z w => fst (fst (m_k k) z) w) loop loop
        (eP_of B2Z (ell_k k)) (eQ_of B2Z (ell_k k))
      = kloop k
    := reading_lc B2Z (ell_k k)
       @ ap (evp _) (eqinv_r (snd loops_cst_eqv) (dg'_k k))
       @ evp_evp_inv _ _.

  (** The composite of [sigma_step], [ua_step] and [ev_step] as a
      single [ap]: it sends a 2-loop [x] to [ap] of
      [r ↦ ptoe(ap_fst(r))(base)] at [x]; so it preserves powers. *)
  Definition Psi (x : refl (pt B2Z) = refl (pt B2Z)) : base = base
    := ap (fun r : pt B2Z = pt B2Z => transport idmap (ap pr1 r) base) x.

  Local Definition inv_path_sigma_hprop_pr1 {A : Type} {P : A -> Type}
    `{forall x, IsHProp (P x)} (u v : sig P) (r : u = v)
    : (equiv_path_sigma_hprop u v)^-1 r = ap pr1 r
    := (pr1_path_path_sigma_hprop u v _)^
       @ ap (fun r => r..1) (eisretr (path_sigma_hprop u v) r).

  Local Definition apD10_ap_ev {X Y : Type} {f g : X -> Y} (q : f = g) (x : X)
    : apD10 q x = ap (fun h => h x) q.
  Proof. destruct q. exact refl. Defined.

  Local Definition ap5 {A1 A2 A3 A4 A5 A6 : Type} (h1 : A1 -> A2) (h2 : A2 -> A3)
    (h3 : A3 -> A4) (h4 : A4 -> A5) (h5 : A5 -> A6) {a a' : A1} (x : a = a')
    : ap (fun r => h5 (h4 (h3 (h2 (h1 r))))) x = ap h5 (ap h4 (ap h3 (ap h2 (ap h1 x)))).
  Proof. destruct x. exact refl. Defined.

  Definition Psi_eq (x : refl (pt B2Z) = refl (pt B2Z))
    : Psi x = fst ev_step (fst ua_step (fst sigma_step x)).
  Proof.
    change (Psi x = apD10 (ap (@equiv_fun S1 S1) (ap (equiv_path S1 S1)
              ((equiv_path_sigma_hprop
                (P := fun p : S1 = S1 => transport (fun X => Tr 0 (S1 = X)) p (tr refl) = tr refl)
                (refl; refl) (refl; refl))^-1
                 (ap (equiv_path_sigma _ (pt B2Z) (pt B2Z))^-1 x)))) base).
    refine (_ @ (apD10_ap_ev _ base)^).
    refine (_ @ (ap (fun y => ap (fun h : S1 -> S1 => h base)
                   (ap (@equiv_fun S1 S1) (ap (equiv_path S1 S1) y)))
                   (inv_path_sigma_hprop_pr1 _ _ _))^).
    exact (ap5 (equiv_path_sigma _ (pt B2Z) (pt B2Z))^-1 pr1 (equiv_path S1 S1)
             (@equiv_fun S1 S1) (fun h : S1 -> S1 => h base) x).
  Defined.

  Definition Psi_inj {x y : refl (pt B2Z) = refl (pt B2Z)} (e : Psi x = Psi y) : x = y.
  Proof.
    pose (E := Eqv_comp sigma_step (Eqv_comp ua_step ev_step)).
    refine ((eqinv_l (snd E) x)^ @ _ @ eqinv_l (snd E) y).
    exact (ap (eqinv (snd E)) ((Psi_eq x)^ @ e @ Psi_eq y)).
  Defined.

  Definition Psi_kloop (k : ℤ) : Psi (kloop k) = loopZ k.
  Proof.
    refine (Psi_eq _ @ _).
    change (fst ev_step (fst ua_step (fst sigma_step
              (eqinv (snd sigma_step) (kloop_id k)))) = loopZ k).
    refine (ap (fun x => fst ev_step (fst ua_step x)) (eqinv_r (snd sigma_step) _) @ _).
    exact (ap (fst ev_step) (eqinv_r (snd ua_step) _)).
  Defined.

  (** [γ :≡ kloop 1] (the generator), and [kloop k = γ^k]. *)
  Definition gamma : refl (pt B2Z) = refl (pt B2Z) := kloop (iplus 1).

  Definition kloop_pow (k : ℤ) : kloop k = loopexp gamma (toInt k).
  Proof.
    apply Psi_inj.
    refine (Psi_kloop k @ _ @ (ap_loopexp _ gamma (toInt k))^).
    exact (ap (fun p => loopexp p (toInt k))
             (Psi_kloop (iplus 1) @ loopexp_succ_r loop zero @ concat_1p loop))^.
  Defined.

  (** [dg'_k] is [dg'_1] after the degree [k] map: [dg'_k = dg'_1 ∘ dg_k]
      as pointed maps, with [dg_k] pointed by [refl]. *)
  Definition dgZ_ptd (k : ℤ) : S1star →* S1star := (dgZ k; refl).

  Definition dg'_comp (k : ℤ) : dg'_k k = pcomp (dg'_k (iplus 1)) (dgZ_ptd k).
  Proof.
    refine (_ @ evp_inv_evp _ (pcomp (dg'_k (iplus 1)) (dgZ_ptd k))).
    apply (ap (evp_inv _)).
    refine (kloop_pow k @ _
              @ (trans_1p (ap (fun z => fst (dg'_k (iplus 1)) (dgZ k z)) loop))^).
    refine (_ @ (ap_compose (dgZ k) (fst (dg'_k (iplus 1))) loop)^).
    refine (_ @ ap (ap (fst (dg'_k (iplus 1)))) (dgZ_loop k)^).
    refine (_ @ (ap_loopexp _ loop (toInt k))^).
    exact (ap (fun p => loopexp p (toInt k)) (S1_rec_loop _ _ _))^.
  Defined.

  (** Write [F_k(z,w) :≡ m_k(z)(w)], with the sides of its square at
      [(loop,loop)] identified with [refl] by [eP_k], [eQ_k]. *)
  Definition F_k (k : ℤ) : S1 -> S1 -> utype B2Z := fun z w => fst (fst (m_k k) z) w.
  Definition eP_k (k : ℤ) := eP_of B2Z (ell_k k).
  Definition eQ_k (k : ℤ) := eQ_of B2Z (ell_k k).

  (** *** [TBD2] in [M]: [swap(m_k) = m_{-k}]

      [swapM] is [swap] of [con:swap-ptd-doms] ([swap_fun]) on [M]; of
      its properties only that its underlying function of two variables
      is [swap2] of that of [m] ([swapM_fun], by definition) is used
      here. *)
  Definition swapM (m : M) : M := swap_fun B2Z S1star S1star m.

  Definition swapM_fun (m : M)
    : (fun z w => fst (fst (swapM m) z) w) = swap2 (fun z w => fst (fst m z) w)
    := refl.

  (** Readings along an identification of functions of two variables are
      transported along its value at the base points. *)
  Definition loops_reading_trp {A B C : Type} {F F' : A -> B -> C} (ρ : F = F')
    {a : A} {b : B} (p : a = a) (q : b = b)
    (eP : refl = ap (fun z => F z b) p) (eQ : refl = ap (F a) q)
    (eP' : refl = ap (fun z => F' z b) p) (eQ' : refl = ap (F' a) q)
    : loops_reading F' p q eP' eQ'
      = transport (fun c => refl c = refl c) (ap (fun G => G a b) ρ) (loops_reading F p q eP eQ).
  Proof. destruct ρ. exact (loops_reading_indep _ _ _ _ _ _ _). Defined.

  (** [B²ℤ] is simply connected: every loop at [pt] is merely [refl]. *)
  Local Definition trp_Tr_refl {X : Type} (p : S1 = X)
    : transport (fun X => Tr 0 (S1 = X)) p (tr refl) = tr p.
  Proof. destruct p. exact refl. Defined.

  Definition B2Z_loop_merely_refl (δ : pt B2Z = pt B2Z) : Tr (-1) (δ = refl).
  Proof.
    pose (s := (trp_Tr_refl δ..1)^ @ δ..2 : tr δ..1 = tr refl :> Tr 0 (S1 = S1)).
    refine (Trunc_functor (-1) _ ((equiv_path_Tr _ _)^-1 s)). intro r.
    refine ((eta_path_sigma δ)^ @ _).
    revert r. generalize (δ..2). generalize (δ..1). intros p q r.
    pose (r' := r^). clearbody r'. clear r. revert q. destruct r'. intro q.
    refine (ap (path_sigma _ (pt B2Z) (pt B2Z) refl) (y := refl) _).
    apply path_ishprop.
  Defined.

  Definition omega2_trp (δ : pt B2Z = pt B2Z) (x : refl (pt B2Z) = refl (pt B2Z))
    : fst omega2_B2Z_eqv (transport (fun c => refl c = refl c) δ x) = fst omega2_B2Z_eqv x.
  Proof.
    refine (@Trunc_rec (-1) _ _ (isSet_IsHSet ℤ_isSet _ _) _ (B2Z_loop_merely_refl δ)).
    intro r. exact (ap (fun d => fst omega2_B2Z_eqv (transport (fun c => refl c = refl c) d x)) r).
  Defined.

  (** Integer powers of an inverse. *)
  Local Definition loopexp_neg_succ {X : Type} {x : X} (p : x = x) (y : Int)
    (IH : loopexp p (int_neg y) = (loopexp p y)^)
    : loopexp p (int_neg (int_succ y)) = (loopexp p (int_succ y))^
    := ap (loopexp p) (int_neg_succ y) @ loopexp_pred_r p _ @ ap (fun r => r @ p^) IH
       @ (inv_pp p _)^ @ ap inverse (loopexp_succ_l p y)^.

  Local Definition loopexp_neg_pred {X : Type} {x : X} (p : x = x) (y : Int)
    (IH : loopexp p (int_neg y) = (loopexp p y)^)
    : loopexp p (int_neg (int_pred y)) = (loopexp p (int_pred y))^
    := ap (loopexp p) (int_neg_pred y) @ loopexp_succ_r p _ @ ap (fun r => r @ p) IH
       @ ap (fun r => _ @ r) (inv_V p)^ @ (inv_pp p^ _)^ @ ap inverse (loopexp_pred_l p y)^.

  Definition loopexp_neg {X : Type} {x : X} (p : x = x) (z : Int)
    : loopexp p (int_neg z) = (loopexp p z)^.
  Proof.
    induction z as [|z IH|z IH] using Int_ind.
    - exact refl.
    - exact (loopexp_neg_succ p _ IH).
    - exact (loopexp_neg_pred p _ IH).
  Defined.

  Definition kloop_neg (k : ℤ) : kloop (zneg k) = (kloop k)^.
  Proof.
    apply Psi_inj.
    refine (Psi_kloop _ @ _ @ (ap_V _ (kloop k))^).
    refine (ap (loopexp loop) (toInt_zneg k) @ loopexp_neg loop (toInt k) @ _).
    exact (ap inverse (Psi_kloop k))^.
  Defined.

  (** The reading of [swap2(F_k)], transported along any loop at [pt],
      is [-k]: the transport does not change it ([omega2_trp]), and the
      reading of [swap2(F_k)] is the inverse of that of [F_k]
      ([loops_reading_swap]), i.e. of [kloop k] ([reading_m_k]). *)
  Definition reading_swap_F_k (k : ℤ) (δ : pt B2Z = pt B2Z)
    : fst omega2_B2Z_eqv (transport (fun c => refl c = refl c) δ
        (loops_reading (swap2 (F_k k)) loop loop (eQ_k k) (eP_k k))) = zneg k.
  Proof.
    refine (omega2_trp _ _ @ _).
    refine (ap (fst omega2_B2Z_eqv) (loops_reading_swap (F_k k) loop loop (eP_k k) (eQ_k k)) @ _).
    refine (ap (fun x => fst omega2_B2Z_eqv x^) (reading_m_k k) @ _).
    exact (ap (fst omega2_B2Z_eqv) (kloop_neg k)^ @ omega2_kloop (zneg k)).
  Defined.

  (** [M_eqv_Z(swap(m_k)) = -k]: [M_eqv_Z] reads off the w-outer
      reading ([reading_lc], after the identification
      [swap(m_k) = evp⁻¹(evp(swap(m_k)))]), and the underlying function
      of two variables of [swap(m_k)] is [swap2(F_k)]. *)
  Local Definition fun2_evp (m : M)
    : (fun z w => fst (fst m z) w) = F_of B2Z (evp _ m)
    := ap (fun X : M => fun z w => fst (fst X z) w) (evp_inv_evp _ m)^.

  Local Definition M_eqv_Z_unfold (m : M)
    : fst M_eqv_Z m = fst omega2_B2Z_eqv (evp _ (fst (lc_eqv B2Z) (evp _ m)))
    := refl.

  Definition M_eqv_Z_swap (k : ℤ) : fst M_eqv_Z (swapM (m_k k)) = zneg k.
  Proof.
    pose (l' := evp _ (swapM (m_k k))).
    pose (ρ := fun2_evp (swapM (m_k k)) : swap2 (F_k k) = F_of B2Z l').
    refine (M_eqv_Z_unfold _ @ _).
    refine (ap (fst omega2_B2Z_eqv) (reading_lc B2Z l')^ @ _).
    refine (ap (fst omega2_B2Z_eqv)
              (loops_reading_trp ρ loop loop (eQ_k k) (eP_k k) (eP_of B2Z l') (eQ_of B2Z l')) @ _).
    exact (reading_swap_F_k k _).
  Defined.

  (** [M_eqv_Z] is injective. *)
  Definition M_inj {m m' : M} (e : fst M_eqv_Z m = fst M_eqv_Z m') : m = m'
    := (eqinv_l (snd M_eqv_Z) m)^ @ ap (eqinv (snd M_eqv_Z)) e @ eqinv_l (snd M_eqv_Z) m'.

  (** [TBD2]: [swap(m_k) = m_{-k}] in [M]. *)
  Definition swap_m_k (k : ℤ) : swapM (m_k k) = m_k (zneg k)
    := M_inj (M_eqv_Z_swap k @ (M_eqv_Z_m (zneg k))^).

  (** *** [TBD2], Avenue 3: the exclusion of [swap(m_1) = m_1]

      Only the squares are used, not [M ≃ ℤ] beyond reading off the
      fillers: if the square of [F_k] were its own transpose, its filler
      [kloop k] would be identified with its inverse, up to transport
      along a loop at [pt]; so [k = -k].  This already holds for the
      underlying functions of two variables, without the pointings. *)
  Definition swap2_F_k_fixed (k : ℤ) (ρ : swap2 (F_k k) = F_k k) : k = zneg k
    := (omega2_kloop k)^ @ ap (fst omega2_B2Z_eqv) (reading_m_k k)^
       @ ap (fst omega2_B2Z_eqv) (loops_reading_trp ρ loop loop (eQ_k k) (eP_k k) (eP_k k) (eQ_k k))
       @ reading_swap_F_k k _.

  Definition swapM_m_k_fixed (k : ℤ) (e : swapM (m_k k) = m_k k) : k = zneg k
    := swap2_F_k_fixed k (ap (fun X : M => fun z w => fst (fst X z) w) e).

  Definition one_ne_minus_one : ¬ (iplus 1 = zneg (iplus 1))
    := fun e => transport (fun x : Int => match x with posS _ => Unit | _ => Empty end)
                  (ap toInt e) tt.

  Definition swap2_F_1_ne : ¬ (swap2 (F_k (iplus 1)) = F_k (iplus 1))
    := fun ρ => one_ne_minus_one (swap2_F_k_fixed _ ρ).

  Definition swapM_m_1_ne : ¬ (swapM (m_k (iplus 1)) = m_k (iplus 1))
    := fun e => one_ne_minus_one (swapM_m_k_fixed _ e).

End MEqvZ.

(** *** Lemma [lem:grpHomOK], the core

    For pointed types [X], [Y], with [c] the constant pointed map, a
    loop [p : c = c] gives, via [ptw_*] in the variant of
    [rem:loops-at-ptd-cst], a pointed map [α_p : X →* ΩY], and hence
    [Ω(α_p) : ΩX → Ω²Y] ([grpHom_fun]).  The core of the lemma is that
    [p ↦ Ω(α_p)] turns path composition into pointwise composition:
    [Ω(α_{qp})(ℓ) = Ω(α_q)(ℓ) · Ω(α_p)(ℓ)] ([grpHom_fun_mult]).  For
    [X :≡ BH] and [Y :≡ B²G] the lemma follows by postcomposing with the
    pointed equivalence [ΩB²G ≃* BG], since [Ω] of a pointed map
    preserves composition ([loops_fun_comp]); see [grpHom_fun_post].

    Proof: [ptw_*(qp)] is the pointwise composite of [ptw_*(q)] and
    [ptw_*(p)] ([con_ptd_homotopy_compo]); [ap] of a pointwise composite
    [x ↦ b(x)·a(x)] along [ℓ] is the horizontal composite of [ap_b(ℓ)]
    and [ap_a(ℓ)] ([ap_ptw_mul], by induction on [ℓ] with a free
    endpoint); and the pointing paths are removed by induction after
    freeing [a(pt)] and [b(pt)] ([ind_pt], [grpHom_alg]). *)
Section GrpHomOK.

  Context `{Funext} (X Y : Ustar).

  Local Notation x0 := (pt X).
  Local Notation y0 := (pt Y).
  Local Notation c := (pt (pmap_ptd X Y)).

  (** The variant of [rem:loops-at-ptd-cst]: the pointing condition
      [a ⋅ refl = refl] of [H(c,c)] turned into [refl = a]. *)
  Definition e_of {a : y0 = y0} (u : a ⋅ refl = refl) : refl = a := trans_1p a ⋅ u⁻¹.

  Definition hpt_loops (k : Hpt c c) : X →* loops Y := (fst k; e_of (snd k)).

  Definition grpHom_fun (p : c = c) (l : x0 = x0) : refl y0 = refl y0
    := loops_fun (hpt_loops (ptw_star_ind p)) l.

  Local Definition ap_ptw_mul (a b : forall x : utype X, y0 = y0) {x1 : utype X} (l : x0 = x1)
    : ap (fun x => b x ⋅ a x) l
      = ap (fun t => t ⋅ a x1) (ap b l) ⋅ ap (fun s => b x0 ⋅ s) (ap a l).
  Proof. destruct l. exact refl. Defined.

  Local Definition ap_trans_refl_r {s t : y0 = y0} (ψ : s = t)
    : ap (fun r => r ⋅ refl) ψ = (trans_1p t)⁻¹ ⋅ (ψ ⋅ trans_1p s).
  Proof. destruct ψ. exact (trans_pV (trans_1p s))⁻¹. Defined.

  Local Definition ap_refl_l {s t : y0 = y0} (φ : s = t) : ap (fun r => refl ⋅ r) φ = φ.
  Proof. destruct φ. exact refl. Defined.

  Local Definition cancel_r_pt {Z : Type} {a b d : Z} (k : b = a) (u : b = d) : (u ⋅ k⁻¹) ⋅ k = u.
  Proof. destruct u. exact (trans_pV k). Defined.

  (** Induction on a pointing condition [u : a ⋅ refl = refl] with [a]
      free: it suffices to treat [a :≡ refl], [u :≡ refl]. *)
  Local Definition ind_pt (P : forall a : y0 = y0, a ⋅ refl = refl -> Type)
    (H0 : P refl refl) (a : y0 = y0) (u : a ⋅ refl = refl) : P a u.
  Proof.
    refine (transport (P a) (cancel_r_pt (trans_1p a) u) _).
    generalize (u ⋅ (trans_1p a)⁻¹). clear u. intro r.
    revert a r. refine (paths_ind_r _ _ _). exact H0.
  Defined.

  (** The path algebra, with [a(pt)], [b(pt)], [ap_a(ℓ)], [ap_b(ℓ)] and
      the pointing conditions free. *)
  Local Definition grpHom_alg (a0 : y0 = y0) (u : a0 ⋅ refl = refl)
    (b0 : y0 = y0) (v : b0 ⋅ refl = refl) (φ : a0 = a0) (ψ : b0 = b0)
    : (e_of (v ⋅ (ap (fun t => b0 ⋅ t) u ⋅ (trans_assoc refl a0 b0)⁻¹)))⁻¹
        ⋅ ((ap (fun t => t ⋅ a0) ψ ⋅ ap (fun s => b0 ⋅ s) φ)
           ⋅ e_of (v ⋅ (ap (fun t => b0 ⋅ t) u ⋅ (trans_assoc refl a0 b0)⁻¹)))
      = ((e_of v)⁻¹ ⋅ (ψ ⋅ e_of v)) ⋅ ((e_of u)⁻¹ ⋅ (φ ⋅ e_of u)).
  Proof.
    revert a0 u φ. refine (ind_pt _ _).
    revert b0 v ψ. refine (ind_pt _ _).
    intros ψ φ.
    exact (trans_1p _ @ ap011 trans (ap_refl_l φ) (ap_trans_refl_r ψ @ trans_1p ψ)
           @ ap011 trans (trans_1p φ)^ (trans_1p ψ)^).
  Defined.

  (** [lem:grpHomOK], the core: [p ↦ Ω(α_p)] sends path composition to
      pointwise composition. *)
  Definition grpHom_fun_mult (p q : c = c) (l : x0 = x0)
    : grpHom_fun (q ⋅ p) l = grpHom_fun q l ⋅ grpHom_fun p l.
  Proof.
    unfold grpHom_fun. rewrite (con_ptd_homotopy_compo p q).
    destruct (ptw_star_ind p) as [a u], (ptw_star_ind q) as [b v].
    change (forall x : utype X, y0 = y0) in a, b.
    change (a x0 ⋅ refl = refl) in u. change (b x0 ⋅ refl = refl) in v.
    unfold loops_fun, hpt_loops, ptw_comp. cbn [fst snd].
    refine (ap (fun z => _ ⋅ (z ⋅ _)) (ap_ptw_mul a b l) @ _).
    exact (grpHom_alg (a x0) u (b x0) v (ap a l) (ap b l)).
  Defined.

  (** Postcomposing with a pointed map [e : ΩY →* B] (for the lemma,
      the pointed equivalence [ΩB²G ≃* BG]) keeps this property. *)
  Definition grpHom_fun_post {B : Ustar} (e : loops Y →* B) (p q : c = c) (l : x0 = x0)
    : loops_fun e (grpHom_fun (q ⋅ p) l)
      = loops_fun e (grpHom_fun q l) ⋅ loops_fun e (grpHom_fun p l).
  Proof.
    refine (ap (loops_fun e) (grpHom_fun_mult p q l) @ _).
    destruct e as [e0 ep]. exact (loops_fun_comp _ e0 _ ep _ _).
  Defined.

End GrpHomOK.

(** *** [TBD1] in [M] (Avenue 1): [m_j ∘ dg_k = m_{jk} = dg_k^* ∘ m_j]

    [M] is the type of concrete homomorphisms from [ℤ] to [grpHom(ℤ,ℤ)]
    (with classifying type [S¹ →* B²ℤ]); multiplying an argument by [k]
    is composition with the homomorphism [dg_k] ([dgZ_ptd]) in the first
    argument, and with [dg_k^* :≡ (f ↦ f ∘ dg_k)] ([pre_dg]) in the
    second.  Both identifications are computed under [M_eqv_Z]:
    - [M_eqv_Z] is [Ω²B²ℤ ≃ ℤ] after [Θ ∘ evp] ([Theta]), and [Θ] is
      [grpHom_fun] at [loop] ([Theta_grpHom]: the two pointed maps
      [S¹ →* ΩB²ℤ] have the same function, and the pointing only
      conjugates, which does nothing on 2-loops by Eckmann-Hilton,
      [evp_indep]); hence [Θ] is a homomorphism ([Theta_mult], from
      [grpHom_fun_mult]) and preserves powers ([Theta_pow]).
    - Precomposition with [dg_k] takes [evp] to its [k]-th power
      ([evp_pcomp_dg]); this gives the first variable
      ([M_eqv_Z_first], [m_k_first]).
    - [ptw_*] commutes with precomposition ([ptw_pre]), so [Θ] of
      [ap_{dg_k^*}(ℓ)] is the [k]-th power of [Θ(ℓ)] ([Theta_pre]); this
      gives the second variable ([M_eqv_Z_second], [m_k_second]).
    - [kloop(j)^k = kloop(jk)] ([kloop_mul], from [kloop_pow]). *)
Section MBilinear.

  Context `{Univalence}.

  Local Notation c := (pt (pmap_ptd S1star B2Z)).
  Local Notation Om := (fst omega2_B2Z_eqv).

  (** [Θ :≡ evp ∘ ptw_*], so that [M_eqv_Z(m) ≡ Ω²B²ℤ≃ℤ (Θ(evp(m)))]. *)
  Definition Theta (l : c = c) : refl (pt B2Z) = refl (pt B2Z)
    := evp _ (fst loops_cst_eqv l).

  Local Definition evp_indep {A : Type} {a : A} {h h' : S1 -> a = a} (Hh : h = h')
    (e : refl = h base) (e' : refl = h' base)
    : e⁻¹ ⋅ (ap h loop ⋅ e) = e'⁻¹ ⋅ (ap h' loop ⋅ e').
  Proof.
    destruct Hh. revert e e'. generalize (ap h loop). generalize (h base).
    intros y α e e'. destruct e.
    refine (trans_is_concat _ _ @ ap (fun u => u @ _) (trans_is_concat _ _) @ _).
    refine (_ @ (trans_is_concat _ _ @ ap (fun u => u @ _) (trans_is_concat _ _))^).
    refine (concat_p1 _ @ concat_1p _ @ _).
    exact ((concat_pp_V α e')^ @ ap (fun u => u @ e'^) (eckmann_hilton α e')).
  Defined.

  Local Definition fst_ptw_star_ind {X' Y' : Ustar} {f g : X' →* Y'} (e : f = g)
    : fst (ptw_star_ind e) = apD10 (ap (fun u : X' →* Y' => fst u) e).
  Proof. destruct e. exact refl. Defined.

  Definition Theta_grpHom (l : c = c) : Theta l = grpHom_fun S1star B2Z l loop.
  Proof.
    unfold Theta, grpHom_fun, loops_fun, evp.
    apply evp_indep. exact (fst_ptw_star_ind l)^.
  Defined.

  Definition Theta_mult (p q : c = c) : Theta (q ⋅ p) = Theta q ⋅ Theta p
    := Theta_grpHom _ @ grpHom_fun_mult S1star B2Z p q loop
       @ ap011 (fun x y => y ⋅ x) (Theta_grpHom p)^ (Theta_grpHom q)^.

  (** A map of loop types preserving composition preserves powers. *)
  Local Definition hom_loopexp {A B : Type} {a : A} {b : B} (f : a = a -> b = b)
    (fm : forall p q, f (q ⋅ p) = f q ⋅ f p) (l : a = a) (n : Int)
    : f (loopexp l n) = loopexp (f l) n.
  Proof.
    pose (f1 := cancelL (f refl) 1 (f refl)
                  (concat_p1 _ @ fm refl refl @ trans_is_concat _ _)).
    pose (fs := fun x => ap f (trans_is_concat _ _)^ @ fm (loopexp l x) l
                         @ trans_is_concat _ _
               : f (loopexp l x @ l) = f (loopexp l x) @ f l).
    induction n as [|z IH|z IH] using Int_ind.
    - exact f1^.
    - exact (ap f (loopexp_succ_r l z) @ fs z @ ap (fun u => u @ f l) IH
             @ (loopexp_succ_r _ z)^).
    - revert IH. generalize (- z)%int. intros w IH.
      apply (cancelR _ _ (f l)).
      refine ((fs (int_pred w))^ @ _).
      refine (ap f ((loopexp_succ_r l (int_pred w))^ @ ap (loopexp l) (int_pred_succ w))
              @ IH @ _).
      exact ((ap (loopexp (f l)) (int_pred_succ w))^ @ loopexp_succ_r _ _).
  Defined.

  Definition Theta_pow (l : c = c) (n : Int) : Theta (loopexp l n) = loopexp (Theta l) n
    := hom_loopexp Theta Theta_mult l n.

  Definition Theta_m (j : ℤ) : Theta (evp _ (m_k j)) = kloop j.
  Proof.
    unfold Theta.
    refine (ap (fun l => evp _ (fst loops_cst_eqv l)) (evp_evp_inv _ _) @ _).
    refine (ap (evp _) (eqinv_r (snd loops_cst_eqv) _) @ _).
    exact (evp_evp_inv _ _).
  Defined.

  Definition kloop_mul (j k : ℤ) : loopexp (kloop j) (toInt k) = kloop (zmul j k)
    := ap (fun u => loopexp u (toInt k)) (kloop_pow j) @ loopexp_mul gamma _ _
       @ ap (loopexp gamma) (toInt_zmul j k)^ @ (kloop_pow (zmul j k))^.

  Local Definition conj_loopexp {A : Type} {a y : A} (e : a = y) (α : y = y) (n : Int)
    : e⁻¹ ⋅ (loopexp α n ⋅ e) = loopexp (e⁻¹ ⋅ (α ⋅ e)) n.
  Proof. destruct e. exact (trans_1p _ @ ap (fun u => loopexp u n) (trans_1p α)^). Defined.

  (** Precomposing with [dg_k] takes [evp] to its [k]-th power. *)
  Definition evp_pcomp_dg {A : Type} {a : A} (g : S1star →* (A; a)) (k : ℤ)
    : evp a (pcomp g (dgZ_ptd k)) = loopexp (evp a g) (toInt k).
  Proof.
    unfold evp.
    refine (ap (fun r => (snd g)⁻¹ ⋅ (r ⋅ snd g))
              (ap_compose (dgZ k) (fst g) loop @ ap (ap (fst g)) (dgZ_loop k)
               @ ap_loopexp (fst g) loop (toInt k)) @ _).
    exact (conj_loopexp (snd g) _ _).
  Defined.

  (** First variable: [m_j ∘ dg_k = m_{jk}]. *)
  Definition M_eqv_Z_first (j k : ℤ) : fst M_eqv_Z (pcomp (m_k j) (dgZ_ptd k)) = zmul j k.
  Proof.
    change (Om (Theta (evp _ (pcomp (m_k j) (dgZ_ptd k)))) = zmul j k).
    refine (ap (fun l => Om (Theta l)) (evp_pcomp_dg (m_k j) k) @ _).
    refine (ap Om (Theta_pow _ _) @ _).
    refine (ap (fun x => Om (loopexp x _)) (Theta_m j) @ _).
    exact (ap Om (kloop_mul j k) @ omega2_kloop _).
  Defined.

  Definition m_k_first (j k : ℤ) : pcomp (m_k j) (dgZ_ptd k) = m_k (zmul j k)
    := M_inj (M_eqv_Z_first j k @ (M_eqv_Z_m _)^).

  (** Precomposition [dg_k^* : (S¹ →* B²ℤ) →* (S¹ →* B²ℤ)], pointed by
      reflexivity. *)
  Definition pre_dg (k : ℤ) : pmap_ptd S1star B2Z →* pmap_ptd S1star B2Z
    := ((fun f => pcomp f (dgZ_ptd k)); refl).

  Definition ptw_pre (k : ℤ) {f g : S1star →* B2Z} (l : f = g)
    : ptw_star_ind (ap (fst (pre_dg k)) l)
      = ((fun x => fst (ptw_star_ind l) (dgZ k x)); snd (ptw_star_ind l)).
  Proof. destruct l. exact refl. Defined.

  Definition Theta_pre (k : ℤ) (l : c = c)
    : Theta (ap (fst (pre_dg k)) l) = loopexp (Theta l) (toInt k).
  Proof.
    refine (Theta_grpHom _ @ _).
    unfold grpHom_fun. rewrite (ptw_pre k l).
    change (evp _ (pcomp (hpt_loops S1star B2Z (ptw_star_ind l)) (dgZ_ptd k))
            = loopexp (Theta l) (toInt k)).
    refine (evp_pcomp_dg _ k @ _).
    exact (ap (fun x => loopexp x _) (Theta_grpHom l)^).
  Defined.

  Local Definition evp_pre_m (j k : ℤ)
    : evp _ (pcomp (pre_dg k) (m_k j)) = ap (fst (pre_dg k)) (evp _ (m_k j)).
  Proof.
    unfold evp.
    exact (trans_1p _ @ ap_compose (fst (m_k j)) (fst (pre_dg k)) loop
           @ ap (ap (fst (pre_dg k))) (trans_1p _)^).
  Defined.

  (** Second variable: [dg_k^* ∘ m_j = m_{jk}]. *)
  Definition M_eqv_Z_second (j k : ℤ)
    : fst M_eqv_Z (pcomp (pre_dg k) (m_k j)) = zmul j k.
  Proof.
    change (Om (Theta (evp _ (pcomp (pre_dg k) (m_k j)))) = zmul j k).
    refine (ap (fun l => Om (Theta l)) (evp_pre_m j k) @ _).
    refine (ap Om (Theta_pre k _) @ _).
    refine (ap (fun x => Om (loopexp x _)) (Theta_m j) @ _).
    exact (ap Om (kloop_mul j k) @ omega2_kloop _).
  Defined.

  Definition m_k_second (j k : ℤ) : pcomp (pre_dg k) (m_k j) = m_k (zmul j k)
    := M_inj (M_eqv_Z_second j k @ (M_eqv_Z_m _)^).

End MBilinear.

(** *** [TBD2], Avenue 3: [swap(m_k) = m_{-k}] from naturality and
    involution

    Let [swap(m_1) = m_j] ([swap_j], [swap_m_1]; [M ≃ ℤ]).  [swap] is
    natural ([swapM_nat]: [swap(m ∘ dg_k) = dg_k^* ∘ swap(m)]: the
    swap data of [m ∘ dg_k] are those of [m] precomposed, and [ptw_*]
    commutes with precomposition, [pre_eqinv]); with [TBD1] this gives
    [swap(m_k) = m_{jk}] ([swap_lin]).  [swap] is an involution
    ([swap_swap]), so [m_1 = m_{j²}], [j² = 1] ([swap_j_sq]) and [j = ±1]
    ([swap_j_pm], [int_mul_eq_one]).  The squares exclude [j = 1]
    ([swapM_m_1_ne]), so [j = -1] ([swap_j_neg]) and
    [swap(m_k) = m_{-k}] ([swap_m_k_av3]).  Unlike [swap_m_k] (Avenue 2)
    this does not compute [M_eqv_Z] on [swap(m_k)]. *)
Section Avenue3.

  Context `{Univalence}.

  Local Definition pre_hpt (k : ℤ) {f g : S1star →* B2Z} (e : f = g) (v : Hpt f g)
    (r : ptw_star_ind e = v)
    : ptw_star_ind (ap (fst (pre_dg k)) e)
      = (((fun x => fst v (dgZ k x)); snd v) : Hpt (pcomp f (dgZ_ptd k)) (pcomp g (dgZ_ptd k))).
  Proof. destruct r. exact (ptw_pre k e). Defined.

  Local Definition eqv_inj {A B : Type} (E : A ≃ B) {x y : A} (r : fst E x = fst E y) : x = y
    := (eqinv_l (snd E) x)^ @ ap (eqinv (snd E)) r @ eqinv_l (snd E) y.

  Definition pre_eqinv (k : ℤ) {f g : S1star →* B2Z} (v : Hpt f g)
    : ap (fst (pre_dg k)) (eqinv (snd (ptw_ind_eqv f g)) v)
      = eqinv (snd (ptw_ind_eqv (pcomp f (dgZ_ptd k)) (pcomp g (dgZ_ptd k))))
          (((fun x => fst v (dgZ k x)); snd v) : Hpt (pcomp f (dgZ_ptd k)) (pcomp g (dgZ_ptd k)))
    := eqv_inj (ptw_ind_eqv (pcomp f (dgZ_ptd k)) (pcomp g (dgZ_ptd k)))
         (pre_hpt k _ v (eqinv_r (snd (ptw_ind_eqv f g)) v)
          @ (eqinv_r (snd (ptw_ind_eqv (pcomp f (dgZ_ptd k)) (pcomp g (dgZ_ptd k)))) _)^).

  (** Naturality of [swap]: [swap(m ∘ dg_k) = dg_k^* ∘ swap(m)].  The
      underlying maps agree by definition; so do the pointings, up to
      [pre_eqinv]. *)
  Definition swapM_nat (m : M) (k : ℤ)
    : swapM (pcomp m (dgZ_ptd k)) = pcomp (pre_dg k) (swapM m).
  Proof.
    pose (d := sd_sigma B2Z (sd_fw B2Z m)).
    pose (v := (fst (snd (snd d)); trans_1p (fst (snd (snd d)) base) @ snd (snd (snd d)))
               : Hpt (pt (pmap_ptd S1star B2Z)) ((fst d base; fst (snd d) base) : S1star →* B2Z)).
    refine (ap (fun q => ((fst (swapM (pcomp m (dgZ_ptd k))); q) : M)) _).
    refine (_ @ (trans_1p (ap (fst (pre_dg k)) (snd (swapM m))))^).
    exact (pre_eqinv k (f := pt (pmap_ptd S1star B2Z))
             (g := (fst d base; fst (snd d) base)) v)^.
  Defined.

  Definition zmul_1_l (k : ℤ) : zmul (iplus 1) k = k
    := toInt_inj (toInt_zmul (iplus 1) k @ int_mul_1_l (toInt k)).

  Definition zmul_m1_l (k : ℤ) : zmul (zneg (iplus 1)) k = zneg k
    := toInt_inj (toInt_zmul (zneg (iplus 1)) k @ int_mul_neg_l (toInt (iplus 1)) (toInt k)
                  @ ap int_neg (int_mul_1_l (toInt k)) @ (toInt_zneg k)^).

  Definition swap_j : ℤ := fst M_eqv_Z (swapM (m_k (iplus 1))).

  Definition swap_m_1 : swapM (m_k (iplus 1)) = m_k swap_j
    := M_inj (M_eqv_Z_m swap_j)^.

  (** Linearity: [swap(m_k) = m_{jk}]. *)
  Definition swap_lin (k : ℤ) : swapM (m_k k) = m_k (zmul swap_j k)
    := ap swapM (m_k_first (iplus 1) k @ ap m_k (zmul_1_l k))^
       @ swapM_nat (m_k (iplus 1)) k @ ap (pcomp (pre_dg k)) swap_m_1
       @ m_k_second swap_j k.

  (** Involution: [j² = 1]. *)
  Definition swap_j_sq : iplus 1 = zmul swap_j swap_j
    := (M_eqv_Z_m (iplus 1))^
       @ ap (fst M_eqv_Z) ((swap_swap B2Z S1star S1star (m_k (iplus 1)))^
                           @ ap swapM swap_m_1 @ swap_lin swap_j)
       @ M_eqv_Z_m _.

  Definition swap_j_pm : (swap_j = iplus 1) + (swap_j = zneg (iplus 1))
    := match int_mul_eq_one (toInt swap_j) (toInt swap_j)
               ((toInt_zmul _ _)^ @ ap toInt swap_j_sq^) with
       | inl e => inl (toInt_inj (y := iplus 1) e)
       | inr e => inr (toInt_inj (y := zneg (iplus 1)) e)
       end.

  (** The squares exclude [j = 1]. *)
  Definition swap_j_neg : swap_j = zneg (iplus 1)
    := match swap_j_pm with
       | inl e => match swapM_m_1_ne (swap_m_1 @ ap m_k e) with end
       | inr e => e
       end.

  (** [TBD2] via Avenue 3. *)
  Definition swap_m_k_av3 (k : ℤ) : swapM (m_k k) = m_k (zneg k)
    := swap_lin k @ ap m_k (ap (fun j => zmul j k) swap_j_neg @ zmul_m1_l k).

End Avenue3.


(** *** Fields (the unlabeled definitions at the end of Section 13.1),
    for abstract commutative rings *)
Section AbsFields.

  Context (R : AbsRing).

  Local Notation "a + b" := (ar_add R a b).
  Local Notation "a · b" := (ar_mul R a b) (at level 40).
  Local Notation "0" := (ar_zero R).
  Local Notation "1" := (ar_one R).

  (** [0] is absorbing: [a · 0 = 0]. *)
  Definition ar_mul_zero_r (a : ar_S R) : a · 0 = 0.
  Proof.
    apply (ag_cancel_l (ar_grp R) (a · 0)).
    refine ((ar_ldistr R a 0 0)^ @ _).
    refine (ap (ar_mul R a) (ag_runit (ar_grp R) 0) @ _).
    exact (ag_runit (ar_grp R) _)^.
  Defined.

  Definition isInvertible (e : ar_S R) : Type
    := ptrunc {a : ar_S R & (e · a = 1) × (a · e = 1)}.

  (** In a non-trivial ring, [0] is not invertible. *)
  Definition zero_not_invertible (nt : ar_isNontrivial R) : ¬ isInvertible 0.
  Proof.
    refine (ptrunc_rec (False_isProp) _).
    intros [a [_ r]]. apply nt.
    exact ((ar_mul_zero_r a)^ @ r).
  Defined.

  Definition isField : Type
    := (ar_isNontrivial R × ar_isComm R) × isContr {x : ar_S R & ¬ isInvertible x}.

  Definition isDiscreteField : Type
    := isField × forall a : ar_S R, ptrunc ((a = 0) ⨿ isInvertible a).

  Definition isLocalRing : Type
    := (ar_isNontrivial R × ar_isComm R)
       × forall a b : ar_S R, isInvertible (a + b) -> ptrunc (isInvertible a ⨿ isInvertible b).

  Definition isHeytingField : Type := isField × isLocalRing.

End AbsFields.
