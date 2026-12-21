(** * Chapter 12 of [abelian.tex]: Abelian groups

    ** Summary of this formalization

    Section 12.1 is an overview without results; Sections 12.4 and 12.6
    are empty and Section 12.5 is a sketch, so they have no file.
    Chapter 11 ([fggroups.tex]) is not formalized; this chapter builds
    on Chapters 2 - 10 ([FinGroups.FinGroups]).  Everything compiles
    with nothing admitted.

    - Section 12.2 ([S02_AbelianGroups.v]):
      - the center [Z(G)];
      - [lemma:center-is-subgroup], [lemma:center-inc-inj-on-paths],
        [lemma:center-inc-surj-on-paths] and [def:abelian-groups]
        ([G] abelian iff [Z(G) → G] is an isomorphism);
      - the universal covering, [eq:id-types-universal-cover] and
        [lemma:universal-cover-simply-connected];
      - [BB G] as a simply connected 2-type, [eq:horizontal-comp]
        (Eckmann-Hilton), [Ω(BB G) ≃ G], [eq:loopspace-A-abelian];
      - Wärn's torsors and his delooping lemma, and
        [xca:sections-as-dependent-functions].
      Stated only: [lemma:universal-cover-is-universal] (its core is
      proved), [thm:abelian-groups-weq-sc2types] (its pieces are
      proved, except the converse [(A,a) ≃* BB(Ω(A,a))]) and [lem:warn-abelian-group].
    - Section 12.3 ([S03_AbHom.v]):
      - [grpHom(G,H)], after showing that [BG →* BBH] is a groupoid;
      - Cagne's proof that composition goes to pointwise
        multiplication (the pasting, [eq:dependent-loopspace-comp], the
        quick induction and the constant case: [cagne_mult_rev],
        [cagne_mult]).
      - [con:set-bij-enriched-hom-to-abs] and the lemma after it, for
        any [H] with [Z(H)] in place of [H] ([grpHom_center_eqv]).
      Stated only: the last lemma of the section.
    - Size: [BB G] and [grpHom(G,H)] have [U]-small copies by
      replacement ([BBG_small], [grpHom_small]). *)

From SymmetryBook Require Export
  Abelian.S02_AbelianGroups
  Abelian.S03_AbHom.
