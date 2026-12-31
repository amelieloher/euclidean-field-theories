module

public import SigmaModel.Proofs.Count.Distance.WeightedNorm
public import SigmaModel.Statements.Count.NearParts
public import SigmaModel.Statements.Count.Runs
public import SigmaModel.Proofs.Count.Contract.AdmittedNorm

/-! CountRawTriangle, CountDistanceLaws and CountRunDistance
(L6953–L6957, L7062, L7094–L7099). -/

public section

open scoped ENNReal

namespace SigmaModel

namespace CountRemainder

variable {n : ℕ} {G : Type} [AddCommGroup G]

private theorem max_le_add_max {x y a b c d : ℝ≥0∞}
    (hx : x ≤ a + b) (hy : y ≤ c + d) :
    max x y ≤ max a c + max b d :=
  max_le (hx.trans (add_le_add (le_max_left ..) (le_max_left ..)))
    (hy.trans (add_le_add (le_max_right ..) (le_max_right ..)))

/-- Subtraction is smooth on the common jet test domain. -/
theorem IsSmooth.sub {T : Periods G} {r : ℕ} {u : ℝ} {a b : CountRemainder n G}
    (ha : a.IsSmooth T r u) (hb : b.IsSmooth T r u) : (a - b).IsSmooth T r u := by
  refine ⟨fun o P E q hq m A => ?_, fun o P E q hq m A => ?_⟩
  · exact ⟨(ha.1 o P E q hq m A).1.sub (hb.1 o P E q hq m A).1,
      (ha.1 o P E q hq m A).2.sub (hb.1 o P E q hq m A).2⟩
  · exact (ha.2 o P E q hq m A).sub (hb.2 o P E q hq m A)

/-- The scaled maximum of all six list norms is subadditive under subtraction. -/
theorem norm_sub_le {T : Periods G} {r M : ℕ} {u p δ ω : ℝ}
    {a b : CountRemainder n G} (ha : a.IsSmooth T r u) (hb : b.IsSmooth T r u) :
    (a - b).norm T r M u p δ ω ≤ a.norm T r M u p δ ω + b.norm T r M u p δ ω := by
  unfold norm
  apply max_le_add_max
  · rw [← ENNReal.add_div]
    apply ENNReal.div_le_div_right
    apply max_le_add_max
    · exact smoothNorm_sub_le ha.2 hb.2
    · apply max_le_add_max
      · exact smoothNorm_sub_le (fun o P E q hq m A => (ha.1 o P E q hq m A).1)
          (fun o P E q hq m A => (hb.1 o P E q hq m A).1)
      · exact smoothNorm_sub_le (fun o P E q hq m A => (ha.1 o P E q hq m A).2)
          (fun o P E q hq m A => (hb.1 o P E q hq m A).2)
  · rw [← ENNReal.add_div]
    apply ENNReal.div_le_div_right
    apply max_le_add_max
    · exact coverNorm_sub_le Periods.plane M p _ _
    · exact max_le_add_max (coverNorm_sub_le T M p _ _) (coverNorm_sub_le T M p _ _)

/-- The difference norm is symmetric. -/
theorem norm_sub_comm (T : Periods G) (r M : ℕ) (u p δ ω : ℝ)
    (a b : CountRemainder n G) :
    (a - b).norm T r M u p δ ω = (b - a).norm T r M u p δ ω := by
  have hs {J : Type} [AddCommGroup J] (S : Periods J) (F H : TermFamily ℂ n J) :
      smoothNorm S r M u p (F - H) = smoothNorm S r M u p (H - F) := by
    rw [← neg_sub H F, smoothNorm_neg]
  have hc {J : Type} [AddCommGroup J] (S : Periods J) (K J' : WeightFamily ℂ n J) :
      coverNorm S M p (K - J') = coverNorm S M p (J' - K) := by
    rw [← neg_sub J' K, coverNorm_neg]
  unfold norm
  rw [show smoothNorm Periods.plane r M u p (a - b).bulkSmooth =
      smoothNorm Periods.plane r M u p (b - a).bulkSmooth from hs _ _ _,
    show smoothNorm T r M u p (a - b).foldedSmooth =
      smoothNorm T r M u p (b - a).foldedSmooth from hs _ _ _,
    show smoothNorm T r M u p (a - b).periodSmooth =
      smoothNorm T r M u p (b - a).periodSmooth from hs _ _ _,
    show coverNorm Periods.plane M p (a - b).bulkCover =
      coverNorm Periods.plane M p (b - a).bulkCover from hc _ _ _,
    show coverNorm T M p (a - b).foldedCover =
      coverNorm T M p (b - a).foldedCover from hc _ _ _,
    show coverNorm T M p (a - b).periodCover =
      coverNorm T M p (b - a).periodCover from hc _ _ _]

/-- Increasing the exponential weight can only increase the remainder norm. -/
theorem norm_mono_exponent (T : Periods G) (r M : ℕ) (u δ ω : ℝ)
    {p p' : ℝ} (hp : p ≤ p') (a : CountRemainder n G) :
    a.norm T r M u p δ ω ≤ a.norm T r M u p' δ ω := by
  unfold norm
  apply max_le_max <;> apply ENNReal.div_le_div_right
  · exact max_le_max (smoothNorm_mono_exponent _ _ _ _ hp _)
      (max_le_max (smoothNorm_mono_exponent _ _ _ _ hp _)
        (smoothNorm_mono_exponent _ _ _ _ hp _))
  · exact max_le_max (coverNorm_mono_exponent _ _ hp _)
      (max_le_max (coverNorm_mono_exponent _ _ hp _) (coverNorm_mono_exponent _ _ hp _))

/-- Smoothness at a given order gives smoothness at every lower order. -/
theorem IsSmooth.mono_order {T : Periods G} {r r' : ℕ} {u : ℝ}
    {a : CountRemainder n G} (ha : a.IsSmooth T r u) (hr : r' ≤ r) :
    a.IsSmooth T r' u := by
  have hr' : (r' : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  exact ⟨fun o P E q hq m A => ⟨(ha.1 o P E q hq m A).1.of_le hr',
      (ha.1 o P E q hq m A).2.of_le hr'⟩,
    fun o P E q hq m A => (ha.2 o P E q hq m A).of_le hr'⟩

omit [AddCommGroup G] in
private theorem sub_sub_cancel_right (a b c : CountRemainder n G) :
    (a - b) - (c - b) = a - c := by
  cases a
  cases b
  cases c
  simp only [HSub.hSub, Sub.sub, CountRemainder.mk.injEq]
  exact ⟨by abel_nf, by abel_nf, by abel_nf, by abel_nf, by abel_nf, by abel_nf⟩

end CountRemainder

theorem CountRawTriangle.proof : CountRawTriangle.Stmt := by
  intro n G _ U s i p _ _ a b c ha hb hc
  unfold CountRemainder.atLevel
  have h := CountRemainder.norm_sub_le (M := s.M i) (p := p) (δ := s.δ i) (ω := s.ω i)
    (ha.sub hb) (hc.sub hb)
  rw [CountRemainder.sub_sub_cancel_right,
    CountRemainder.norm_sub_comm U 7 (s.M i) (s.u i) p (s.δ i) (s.ω i) c b] at h
  exact h

theorem CountDistanceLaws.proof : CountDistanceLaws.Stmt := by
  intro n G _ U s i hδ hω a b c ha hb hc
  refine ⟨CountRawTriangle.proof U s i 32 hδ hω a b c ha hb hc, ?_⟩
  exact CountRemainder.norm_mono_exponent U 7 (s.M i) (s.u i) (s.δ i) (s.ω i)
    (by norm_num) (a - b)

theorem CountRunDistance.proof : CountRunDistance.Stmt := by
  intro n G _ U s i hδ hω w a b ha hb
  have hA : a.atLevel U s i 7 32 ≤ 2 := by
    simpa using CountAdmittedNorm.proof U s i 8 7 64 32 2 w turnCodes a hδ hω
      (by decide) (by norm_num) ha
  have hB : b.atLevel U s i 7 32 ≤ 2 := by
    simpa using CountAdmittedNorm.proof U s i 8 7 64 32 2 w turnCodes b hδ hω
      (by decide) (by norm_num) hb
  calc
    (a - b).atLevel U s i 7 32 ≤ a.atLevel U s i 7 32 + b.atLevel U s i 7 32 :=
      CountRemainder.norm_sub_le (ha.isSmooth.mono_order (by decide))
        (hb.isSmooth.mono_order (by decide))
    _ ≤ 2 + 2 := add_le_add hA hB
    _ = 4 := by norm_num

end SigmaModel
