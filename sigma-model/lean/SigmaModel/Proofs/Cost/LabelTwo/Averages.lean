module

public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Statements.Cost.Labels

/-! Microscopic conditional averages and the coefficient telescope at L4878–L4892. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostLabelTwo

variable {n R : ℕ} [NeZero R] {β : ℝ}
local notation "Ω" => Config (Site R R) n
local notation "ν" => torusLaw β R R n

omit [NeZero R] in
/-- The literal exterior average depends only on the spins off its resampling region. -/
theorem exteriorAvg_dependsOn (D : Finset (Site R R)) (f : Ω → ℝ) :
    DependsOn (liftExteriorAvg β D f) ((D : Set (Site R R))ᶜ) := by
  intro η ζ h
  have hg (q : Config D n) : glue D q η = glue D q ζ := by
    funext x
    by_cases hx : x ∈ D
    · rw [glue_of_mem _ _ hx, glue_of_mem _ _ hx]
    · rw [glue_of_notMem _ _ hx, glue_of_notMem _ _ hx]
      exact h x hx
  unfold liftExteriorAvg
  have he : condLaw β D η = condLaw β D ζ := by
    unfold condLaw
    simp only [hg]
  simp only [hg, he]

/-- The averaging kernel of the conditional law fixes the torus law and contracts moments. -/
theorem exteriorAvg_memLp (hn : 0 < n) (D : Finset (Site R R))
    {f : Ω → ℝ} (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p)
    (hLp : MemLp f (ENNReal.ofReal p) ν) :
    Measurable (liftExteriorAvg β D f) ∧
      MemLp (liftExteriorAvg β D f) (ENNReal.ofReal p) ν ∧
      lpNorm (liftExteriorAvg β D f) (ENNReal.ofReal p) ν ≤ lpNorm f (ENNReal.ofReal p) ν := by
  obtain ⟨κ, hκ, hEq⟩ := Bg.CondUpdateKernel.proof n R R hn β D
  let : IsMarkovKernel κ := hκ
  have hb : (torusLaw β R R n).bind κ = torusLaw β R R n := by
    change (torusLaw β R R n).bind (fun η => κ η) = _
    simp only [hEq]
    exact (Bg.TorusDisintegration.proof n hn β R R).2 D
  have he (η : Ω) : (∫ q, f q ∂κ η) = liftExteriorAvg β D f η := by
    rw [hEq, Bg.condUpdate, integral_map (continuous_glue D η).measurable.aemeasurable
      hf.aestronglyMeasurable]
    rfl
  have h := Bg.LpTools.proof.2.2.2.2.1 Ω Ω ℝ ν κ p f hp (hb.symm ▸ hLp)
  rw [hb] at h
  exact ⟨by simpa only [he] using hf.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable,
    by simpa only [he] using h.2.1, by simpa only [he] using h.2.2⟩

/-- Forward integration of a measurable history coefficient gives a measurable field. -/
theorem liftHat_measurable {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    {J : ℕ} (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ l < J, (g l).IsRegular A ∧ 0 < b l)
    {f : X.LocHistory J n → ℝ} (hf : Measurable f) :
    Measurable (X.liftHat g b f) := by
  obtain ⟨κ, hκ, hEq, _⟩ := Tools.liftFutureLaw_kernel (X := X) (g := g) (b := b) A hn β hr
  let : IsMarkovKernel κ := hκ
  have h : Measurable fun z : Config (X.Grp 0) n ×
      (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) => f (Fin.cases z.1 z.2) := by
    have hc : Continuous (fun z : Config (X.Grp 0) n ×
        (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) =>
        (Fin.cases z.1 z.2 : X.LocHistory J n)) := by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact continuous_fst
      · exact (continuous_apply k).comp continuous_snd
    exact hf.comp hc.measurable
  have he (η : Config (X.Grp 0) n) :
      (∫ q, f (Fin.cases η q) ∂κ η) = X.liftHat g b f η := by
    rw [hEq]
    rfl
  simpa only [he] using (h.stronglyMeasurable.integral_kernel_prod_right'
    (κ := κ)).measurable

omit [NeZero R] in
/-- Conditional averages on nested sets telescope at the coarsest retained level. -/
theorem exteriorAvg_telescope (f : Ω → ℝ) (D : ℕ → Finset (Site R R)) (i : ℕ) :
    f = fun η => liftExteriorAvg β (D i) f η +
      (∑ l ∈ Finset.range i,
        (liftExteriorAvg β (D l) f η - liftExteriorAvg β (D (l + 1)) f η)) +
      (f η - liftExteriorAvg β (D 0) f η) := by
  funext η
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

/-- The real norm version of contraction in the exponent for probability measures. -/
theorem lpNorm_exponent_mono {S : Type} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {f : S → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) μ) :
    lpNorm f (ENNReal.ofReal p) μ ≤ lpNorm f (ENNReal.ofReal q) μ := by
  simp only [← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq))

/-- The successive exterior means inherit the inverse-power error bound at both endpoints. -/
theorem exteriorAvg_difference {q a N C : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a)
    (hN : 0 ≤ N) (hC : 0 ≤ C) {k l : ℕ} (hl : l < k)
    (f : Ω → ℝ) (D E : Finset (Site R R))
    (hD : MemLp (f - liftExteriorAvg β D f) (ENNReal.ofReal q) ν)
    (hE : MemLp (f - liftExteriorAvg β E f) (ENNReal.ofReal q) ν)
    (hD' : lpNorm (f - liftExteriorAvg β D f) (ENNReal.ofReal q) ν ≤
      C * (1 + (k - l : ℕ) : ℝ) ^ (-a) * N)
    (hE' : lpNorm (f - liftExteriorAvg β E f) (ENNReal.ofReal q) ν ≤
      C * (1 + (k - (l + 1) : ℕ) : ℝ) ^ (-a) * N) :
    MemLp (liftExteriorAvg β D f - liftExteriorAvg β E f) (ENNReal.ofReal q) ν ∧
      lpNorm (liftExteriorAvg β D f - liftExteriorAvg β E f) (ENNReal.ofReal q) ν ≤
        (C * (1 + 2 ^ a)) * (1 + (k - l : ℕ) : ℝ) ^ (-a) * N := by
  have he : liftExteriorAvg β D f - liftExteriorAvg β E f =
      (f - liftExteriorAvg β E f) - (f - liftExteriorAvg β D f) := by
    funext η
    simp only [Pi.sub_apply]
    ring
  have hpow : (1 + (k - (l + 1) : ℕ) : ℝ) ^ (-a) ≤
      2 ^ a * (1 + (k - l : ℕ) : ℝ) ^ (-a) := by
    have hn : k - l = (k - (l + 1)) + 1 := by omega
    have hb : (1 + (k - l : ℕ) : ℝ) / 2 ≤ 1 + (k - (l + 1) : ℕ) := by
      rw [hn, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) (k - (l + 1))]
    calc
      _ ≤ ((1 + (k - l : ℕ) : ℝ) / 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hb (neg_nonpos.mpr ha)
      _ = _ := by
        rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 1 + (k - l : ℕ)) (by norm_num),
          show (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ a)⁻¹ from Real.rpow_neg (by norm_num) a,
          div_inv_eq_mul, mul_comm]
  rw [he]
  refine ⟨hE.sub hD, (lpNorm_sub_le hE (ENNReal.one_le_ofReal.mpr hq)).trans ?_⟩
  calc
    _ ≤ C * (1 + (k - (l + 1) : ℕ) : ℝ) ^ (-a) * N +
        C * (1 + (k - l : ℕ) : ℝ) ^ (-a) * N := add_le_add hE' hD'
    _ ≤ C * (2 ^ a * (1 + (k - l : ℕ) : ℝ) ^ (-a)) * N +
        C * (1 + (k - l : ℕ) : ℝ) ^ (-a) * N := by gcongr
    _ = _ := by ring

end SigmaModel.CostLabelTwo
