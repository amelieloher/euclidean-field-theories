module

public import KPZ.Statements.Sec11.Limit

/-! Topological facts about the spaces of the strong limit (Theorem 11.1) that instance search does
not find by itself. They concern the spaces of `LimitSpace` and `Limit` with the σ-algebras fixed
there; no statement depends on them. -/

public section

open MeasureTheory

namespace KPZ

/-- The ordered pairs of times form an open subset of the plane of pairs of times. -/
instance instLocallyCompactSpaceOrderedTimes : LocallyCompactSpace OrderedTimes :=
  (isOpen_lt continuous_fst continuous_snd).locallyCompactSpace

/-- The space of continuous functions on pairs of points of the plane is Polish. -/
instance instPolishSpaceKernelSlice : PolishSpace KernelSlice where

/-- The space of landscapes is Polish. -/
instance instPolishSpaceLandscape : PolishSpace Landscape where

end KPZ
