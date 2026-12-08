(** * Chapter 13 of [fields.tex]: Rings, fields and vector spaces

    ** Summary of this formalization

    Only Section 13.1 ([S01_Rings.v]) has been started: abstract and
    mixed rings (13.1.1, 13.1.2: [AbsRing], [MixRing], the integers as a
    mixed ring, and [USym R] of a mixed ring as an abstract ring), pointed
    homotopies, the functor [O] with [O = e ∘ Ω], the pointed equivalence
    [swap] ([con:swap-ptd-doms]), fields over abstract rings, and the
    questions of Example [exa:BZ-BZ-BBZ]: the equivalence [M ≃ ℤ]
    sends [m_k] to [k]; [TBD1]: [m_j ∘ dg_k = m_{jk} = dg_k^* ∘ m_j]
    ([m_k_first], [m_k_second], via the core of [lem:grpHomOK]);
    [TBD2]: swapping the arguments of a function of two variables
    inverts the 2-loop of its square, so [swap(m_k) = m_{-k}]
    ([swap_m_k]); the
    same via Avenue 3 ([swap_m_k_av3]: [swap] is natural and an
    involution, so [swap(m_k) = m_{±k}], and the squares exclude
    [swap(m_1) = m_1], [swapM_m_1_ne]).  The
    chapter is still in flux; the other results are not formalized
    yet.  It builds on Chapters 2 - 10
    ([FinGroups.FinGroups]).  Everything compiles with nothing
    admitted. *)

From SymmetryBook Require Export
  Fields.S01_Rings.
