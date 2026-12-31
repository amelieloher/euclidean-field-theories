module

public import KPZ.Defs.Plane
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra

/-! # Continuous fields and pathwise maximisation in the strong limit -/

@[expose] public noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace KPZ

/-- The time pairs `s < t` of the first field. -/
abbrev OrderedTimes := {st : ℝ × ℝ // st.1 < st.2}

/-- A spatial slice of the two-ended field, with the compact-open topology
(Step 2 of the proof of Theorem 11.1). -/
abbrev KernelSlice := C(Plane × Plane, ℝ)

/-- The two-ended field on its open time domain, with the compact-open topology. -/
abbrev Landscape := C(OrderedTimes × (Plane × Plane), ℝ)

/-- The height field with the compact-open topology. -/
abbrev LimitHeight := C(ℝ × Plane, ℝ)

/-- Evaluation of `𝓛_{s,t}(x,y)` (Section 3.2). -/
def landscapeValue (L : Landscape) (s t : ℝ) (hst : s < t) (x y : Plane) : ℝ :=
  L (⟨(s, t), hst⟩, (x, y))

/-- The gain `𝒢_{s,t}(x,y) = 𝓛_{s,t}(x,y) + |x-y|²/(2(t-s))`
(Section 11.1). -/
def landscapeGain (L : Landscape) (s t : ℝ) (hst : s < t) (x y : Plane) : ℝ :=
  landscapeValue L s t hst x y + ‖x - y‖ ^ 2 / (2 * (t - s))

/-- Restrict `𝓛` to an ordered time pair (Step 2 of the proof of Theorem 11.1). -/
def kernelSlice (L : Landscape) (st : OrderedTimes) : KernelSlice :=
  L.comp ⟨fun z => (st, z), by fun_prop⟩

/-- Restrict `h` to time `t` (Step 2 of the proof of Theorem 11.1). -/
def limitHeightSlice (h : LimitHeight) (t : ℝ) : C(Plane, ℝ) :=
  h.comp ⟨fun x => (t, x), by fun_prop⟩

/-- Shape `h_t - h_t(0)` (Theorem 11.1). -/
def limitShape (h : LimitHeight) (t : ℝ) : C(Plane, ℝ) :=
  limitHeightSlice h t - ContinuousMap.const Plane (h (t, 0))

/-- `a` is the maximum value of `f`, and the maximum is attained (Section 3.2). -/
def IsAttainedMax {α : Type*} (f : α → ℝ) (a : ℝ) : Prop :=
  (∀ x, f x ≤ a) ∧ ∃ x, f x = a

/-- Two-ended part of (3.8) at a given cut (Section 3.2). -/
def HasMaxCompositionAt (L : Landscape) (s u t : ℝ) (hsu : s < u) (hut : u < t) : Prop :=
  ∀ x y, IsAttainedMax
    (fun z => landscapeValue L s u hsu x z + landscapeValue L u t hut z y)
    (landscapeValue L s t (hsu.trans hut) x y)

/-- One-ended part of (3.8) at fixed times (Section 3.2). -/
def HasHeightUpdateAt (L : Landscape) (h : LimitHeight) (s t : ℝ) (hst : s < t) : Prop :=
  ∀ y, IsAttainedMax (fun x => h (s, x) + landscapeValue L s t hst x y) (h (t, y))

/-- Definition 11.6. A continuous path on `[s,t]` is
optimal if every partition sum equals the two-ended value. The existing `Path` carrier extends
the path continuously to the line. All tests are in `[s,t]`, and extending by clamping gives
a representative of every source path. A partition with `n+1` edges is indexed by `Fin (n+2)`. -/
def IsOptimalPath (L : Landscape) (s t : ℝ) (hst : s < t) (X : Path) : Prop :=
  ∀ (n : ℕ) (u : Fin (n + 2) → ℝ) (hu : StrictMono u),
    u 0 = s → u (Fin.last (n + 1)) = t →
      landscapeValue L s t hst (X s) (X t) =
        ∑ i : Fin (n + 1),
          landscapeValue L (u i.castSucc) (u i.succ) (hu (Fin.castSucc_lt_succ))
            (X (u i.castSucc)) (X (u i.succ))

/-- Two paths meet at a time in the specified set (Definition 11.6,
Lemma 11.11). The caller uses a subset of both time domains. -/
def PathsMeetIn (I : Set ℝ) (X Y : Path) : Prop :=
  ∃ u ∈ I, X u = Y u

/-- All two-ended optimisers exist, with the specified starts and ends (Lemma 11.7). -/
def HasOptimalPaths (L : Landscape) : Prop :=
  ∀ (s t : ℝ) (hst : s < t) (x y : Plane),
    ∃ X : Path, X s = x ∧ X t = y ∧ IsOptimalPath L s t hst X

/-- The maximisation from starting height `f` at time `s` (Section 3.2).
Attainment and finiteness are expressed separately using `IsAttainedMax`. -/
def heightUpdateSup (L : Landscape) (f : C(Plane, ℝ)) (s t : ℝ) (hst : s < t)
    (y : Plane) : EReal :=
  ⨆ x : Plane, ((f x + landscapeValue L s t hst x y : ℝ) : EReal)

/-- Growth seminorm `[f]_n`. The caller uses `n > 0`. -/
def initialGrowth (f : C(Plane, ℝ)) (n : ℝ) : ℝ≥0∞ :=
  ⨆ y : Plane, ENNReal.ofReal (|f y - f 0| / (n + ‖y‖))

/-- Allowed start at a scale of duration `r` with size `q`. -/
def IsAllowedStart (τ r q s : ℝ) (y : Plane) : Prop :=
  s ≤ τ - 8 * r ∧ ‖y‖ ≤ (τ - s) * Real.sqrt (q / r)

/-- Allowed end at a scale of duration `r` with size `q`. -/
def IsAllowedEnd (τ r q t : ℝ) (x : Plane) : Prop :=
  τ - r / 4 ≤ t ∧ t ≤ τ ∧ ‖x‖ ≤ Real.sqrt (r * q)

/-- A good scale at `τ`, parameterised by its duration and size (Lemma 11.12). -/
def IsGoodScaleAt (L : Landscape) (τ r q : ℝ) : Prop :=
  ∀ (s t s' t' : ℝ) (hst : s < t) (hst' : s' < t') (X Y : Path),
    IsAllowedStart τ r q s (X s) → IsAllowedStart τ r q s' (Y s') →
    IsAllowedEnd τ r q t (X t) → IsAllowedEnd τ r q t' (Y t') →
    IsOptimalPath L s t hst X → IsOptimalPath L s' t' hst' Y →
    PathsMeetIn (Icc (τ - 2 * r) (τ - r)) X Y

/-- The three conditions for a meeting interval starting at `a`
(Lemma 11.10). The interval has duration one in the current units. -/
def IsMeetingInterval (L : Landscape) (a α ζ z : ℝ) : Prop :=
  ∃ ha : a < a + 1,
    z ≤ landscapeGain L a (a + 1) ha 0 0 ∧
    (∀ x y, landscapeGain L a (a + 1) ha x y ≤
      (1 + ζ) * z + (1 + ‖x‖ + ‖y‖) ^ α) ∧
    ∀ X Y : Path, IsOptimalPath L a (a + 1) ha X → IsOptimalPath L a (a + 1) ha Y →
      (∀ u ∈ ({a, a + 1} : Set ℝ), ‖X u‖ ≤ z ^ (4 : ℕ) ∧ ‖Y u‖ ≤ z ^ (4 : ℕ)) →
      (99 / 100 : ℝ) * z ≤ landscapeGain L a (a + 1) ha (X a) (X (a + 1)) →
      (99 / 100 : ℝ) * z ≤ landscapeGain L a (a + 1) ha (Y a) (Y (a + 1)) →
      PathsMeetIn (Icc a (a + 1)) X Y

/-- `E_k = [-k,k] × B̄_k`. -/
def observationBox (k : ℕ) : Set (ℝ × Plane) :=
  Icc (-(k : ℝ)) k ×ˢ Metric.closedBall 0 k

/-- The pathwise attraction identity, with both maxima attained and the time arguments in their
domain (Theorem C). -/
def AttractsOn (L : Landscape) (h : LimitHeight) (E : Set (ℝ × Plane))
    (T : ℝ) (f : C(Plane, ℝ)) : Prop :=
  ∃ hT : -T < 0, ∃ a : ℝ,
    IsAttainedMax (fun y => f y + landscapeValue L (-T) 0 hT y 0) a ∧
    ∀ z ∈ E, ∃ hz : -T < z.1,
      IsAttainedMax (fun y => f y + landscapeValue L (-T) z.1 hz y z.2) (h z + a)

/-- The growth envelope in the quantitative attraction statement (Theorem C). -/
def HasAttractionGrowth (T : ℝ) (f : C(Plane, ℝ)) : Prop :=
  ∀ x, |f x - f 0| ≤ T ^ (1 / 50 : ℝ) * (1 + ‖x‖) ^ (9 / 10 : ℝ)

/-- `f = o(|x|)` at spatial infinity (Theorem C). -/
def IsSublinear (f : C(Plane, ℝ)) : Prop :=
  Tendsto (fun x => |f x| / ‖x‖) (cocompact Plane) (𝓝 0)

/-- Difference of the two flat-start suprema, where both are finite.
Limit theorems use this expression together with eventual attainment. -/
def flatHeight (L : Landscape) (t : ℝ) (x : Plane) (T : ℝ) : ℝ :=
  if ht : -T < t ∧ -T < 0 then
    (heightUpdateSup L 0 (-T) t ht.1 x).toReal - (heightUpdateSup L 0 (-T) 0 ht.2 0).toReal
  else 0

end KPZ
