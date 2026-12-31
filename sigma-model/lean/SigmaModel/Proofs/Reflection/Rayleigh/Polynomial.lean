module

public import SigmaModel.Statements.Reflection.Edge
import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower
import SigmaModel.Proofs.Reflection.Rayleigh.Comparison
import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
import SigmaModel.Proofs.Reflection.Form.Plane
import SigmaModel.Proofs.Reflection.Limits.Symmetry
import SigmaModel.Proofs.Reflection.Moments.Spin

/-!
# PlanePolynomialRayleigh (L6612–L6616)

The covariance comparison bounds polynomial moments by axial correlations.
Log-convexity gives a lower bound by powers of the polynomial's Rayleigh quotient,
which can then be compared to the axial root limit.
-/

public section

open Filter MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel
namespace ReflectionRayleigh

local notation "Ω" => Config (Site 0 0)
variable {n : ℕ}

/-- A half-plane coordinate polynomial is a bounded measurable finite-site test. -/
theorem halfPolynomial_local {F : Ω n → ℝ} (hF : IsHalfPolynomial F) : IsHalfLocal F := by
  obtain ⟨A, p, hA, rfl⟩ := hF
  have hc := Bg.PolyDense.continuous_spinPolynomial A p
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable, ⟨C, fun q => hC q (Set.mem_univ q)⟩, A, hA, ?_⟩
  intro q r h
  unfold Bg.spinPolynomial
  apply congrArg (fun f => p.eval f)
  funext i
  rw [h i.1 (Finset.mem_coe.mpr i.1.2)]

private theorem moment_cut {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (k l r : ℕ) :
    reflForm μ.1 F (F ∘ shiftOne^[k + l + r]) =
      reflForm μ.1 (F ∘ shiftOne^[k]) ((F ∘ shiftOne^[l]) ∘ shiftOne^[r]) := by
  rw [Nat.add_assoc, reflForm_split hβ hμ hF hF, Function.iterate_add,
    Function.comp_assoc]

private theorem polynomial_logConvex {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (j : ℕ) :
    reflForm μ.1 F (F ∘ shiftOne^[j + 1]) ^ 2 ≤
      reflForm μ.1 F (F ∘ shiftOne^[j]) * reflForm μ.1 F (F ∘ shiftOne^[j + 2]) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let k := j / 2
  let r := j % 2
  have hj : j = k + k + r := by dsimp [k, r]; omega
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  have hlocal : ∀ H : Ω n → ℝ, IsHalfLocal H → IsHalfLocal (H ∘ shiftOne^[r]) :=
    fun _ hH => halfLocal_iterate hH r
  have hsymm (H K : Ω n → ℝ) (hH : IsHalfLocal H) (hK : IsHalfLocal K) :
      reflForm μ.1 H (K ∘ shiftOne^[r]) = reflForm μ.1 K (H ∘ shiftOne^[r]) := by
    rcases hr with h | h
    · simpa [h] using (PlaneReflectionTransfer.proof n hn β hβ μ hμ H K hH hK).1
    · simpa [h] using bond_symm hβ hμ hH hK
  have hpos (H : Ω n → ℝ) (hH : IsHalfLocal H) : 0 ≤ reflForm μ.1 H (H ∘ shiftOne^[r]) := by
    have hp := PlaneCutPositivity.proof n hn β hβ μ hμ H hH
    rcases hr with h | h
    · simpa [h] using hp.1
    · simpa [h] using hp.2
  have hK := halfLocal_iterate hF k
  have hL := halfLocal_iterate hF (k + 1)
  have hcs := cut_cauchySchwarz _ hlocal hsymm hpos hK hL
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hpos _ hK), Real.sq_sqrt (hpos _ hL),
    ← moment_cut hβ hμ hF, ← moment_cut hβ hμ hF, ← moment_cut hβ hμ hF] at hsq
  rwa [show k + (k + 1) + r = j + 1 by omega, ← hj,
    show k + 1 + (k + 1) + r = j + 2 by omega] at hsq

private theorem logConvex_pow_lower {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) (h1 : 0 < a 1) :
    ∀ j, a 0 * (a 1 / a 0) ^ j ≤ a j := by
  have ha₀ := pos_of_mul_pos_left ((sq_pos_of_pos h1).trans_le (hlog 0)) (ha 2)
  let r := a 1 / a 0
  have hr : 0 < r := div_pos h1 ha₀
  have hstep (j : ℕ) : 0 < a j ∧ r * a j ≤ a (j + 1) := by
    induction j with
    | zero => exact ⟨ha₀, (div_mul_cancel₀ _ ha₀.ne').le⟩
    | succ j ih =>
      refine ⟨(mul_pos hr ih.1).trans_le ih.2, (le_of_mul_le_mul_right ?_ ih.1)⟩
      calc
        r * a (j + 1) * a j = (r * a j) * a (j + 1) := by ring
        _ ≤ a (j + 1) * a (j + 1) := mul_le_mul_of_nonneg_right ih.2 (ha _)
        _ ≤ a (j + 2) * a j := by simpa [pow_two, mul_comm] using hlog j
  intro j
  change a 0 * r ^ j ≤ a j
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = r * (a 0 * r ^ j) := by rw [pow_succ]; ring
      _ ≤ r * a j := mul_le_mul_of_nonneg_left ih hr.le
      _ ≤ _ := (hstep j).2

private theorem rayleigh_of_axial_bound {a s : ℕ → ℝ} {ρ C : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : ∀ j, 0 ≤ s j) (hρ₀ : 0 ≤ ρ) (hC : 0 < C)
    (hlog : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2))
    (hbound : ∀ j, a (j + 1) ≤ C * s (j + 1))
    (hρ : Tendsto (fun j : ℕ => s (j + 1) ^ (1 / ((j + 1 : ℕ) : ℝ))) atTop (𝓝 ρ)) :
    a 1 ≤ ρ * a 0 := by
  rcases (ha 1).eq_or_lt with hz | h1
  · rw [← hz]
    exact mul_nonneg hρ₀ (ha 0)
  have ha₀ := pos_of_mul_pos_left ((sq_pos_of_pos h1).trans_le (hlog 0)) (ha 2)
  let r := a 1 / a 0
  have hr : 0 ≤ r := div_nonneg h1.le ha₀.le
  let e (j : ℕ) : ℝ := 1 / ((j + 1 : ℕ) : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hconst {c : ℝ} (hc : 0 < c) : Tendsto (fun j => c ^ e j) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (b := 0) hc.ne').tendsto.comp he
  have hl : Tendsto (fun j => a 0 ^ e j * r) atTop (𝓝 r) := by
    simpa only [one_mul] using (hconst ha₀).mul_const r
  have hh : Tendsto (fun j => C ^ e j * s (j + 1) ^ e j) atTop (𝓝 ρ) := by
    simpa only [one_mul] using (hconst hC).mul hρ
  apply (div_le_iff₀ ha₀).mp
  apply le_of_tendsto_of_tendsto' hl hh
  intro j
  have hroot := Real.rpow_le_rpow (show 0 ≤ a 0 * r ^ (j + 1) by positivity)
    ((logConvex_pow_lower ha hlog h1 (j + 1)).trans (hbound j))
    (show 0 ≤ e j by dsimp [e]; positivity)
  rwa [Real.mul_rpow ha₀.le (pow_nonneg hr _), Real.mul_rpow hC.le (hs _),
    root_natPow hr] at hroot

private theorem polynomial_transport (A : Finset (Site 0 0)) (p : MvPolynomial (A × Fin n) ℝ)
    {f : Site 0 0 → Site 0 0} (hf : Function.Injective f) :
    ∃ p' : MvPolynomial (A.image f × Fin n) ℝ,
      p'.totalDegree ≤ p.totalDegree ∧ rotorCoeffNorm p' = rotorCoeffNorm p ∧
        ∀ q : Ω n, Bg.spinPolynomial (A.image f) p' q = Bg.spinPolynomial A p (q ∘ f) := by
  classical
  let e (i : A × Fin n) : A.image f × Fin n :=
    (⟨f i.1, Finset.mem_image_of_mem f i.1.2⟩, i.2)
  have he : Function.Injective e := by
    intro i j h
    have h₁ : f i.1 = f j.1 := congrArg (fun x => x.1.val) h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (hf h₁)) h₂
  refine ⟨rename e p, totalDegree_rename_le _ _, ?_, fun q => ?_⟩
  · exact rotorCoeffNorm_rename e he p
  · rw [Bg.spinPolynomial, Bg.spinPolynomial, eval_rename]
    rfl

private theorem correlation_of_separation {hn : 3 ≤ n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 < β) (hμ : IsDyadicPlaneLimit (by omega : 0 < n) β μ)
    {t : ℕ} {x y : Site 0 0} (ht : 1 ≤ t) (hxy : (t : ℤ) ≤ coordInt y.1 - coordInt x.1) :
    (∫ q, inner ℝ (q x : Amb n) (q y) ∂μ.1) ≤ axialCorr μ.1 t := by
  let d : ℤ := coordInt y.1 - coordInt x.1
  let k : ℕ := d.toNat
  have hk : (k : ℤ) = d := Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg t) hxy)
  have htk : t ≤ k := by
    exact_mod_cast (show (t : ℤ) ≤ (k : ℤ) by rw [hk]; exact hxy)
  let s : ℤ := coordInt (y.2 - x.2)
  have hpres := DyadicPlaneSpatialSymmetry.proof n (by omega) β μ hμ x (false, false, false)
  let f (q : Ω n) := inner ℝ (q (0, 0) : Amb n) (q ((k : ZMod 0), (s : ZMod 0)))
  have hf : Continuous f := by unfold f; fun_prop
  have htrans := integral_preserving hpres hf.measurable
  have heq : (fun q => f (fun z => q (x + sqMap (false, false, false) z))) =
      fun q : Ω n => inner ℝ (q x : Amb n) (q y) := by
    funext q
    have hsite (z : Site 0 0) : sqMap (false, false, false) z = z := by
      rcases z with ⟨a, b⟩
      simp [sqMap]
    have hsum : x + (((k : ZMod 0), (s : ZMod 0)) : Site 0 0) = y := by
      apply Prod.ext
      · change coordInt x.1 + (k : ℤ) = coordInt y.1
        rw [hk, add_sub_cancel]
      · change x.2 + (y.2 - x.2) = y.2
        exact add_sub_cancel _ _
    simp only [f, hsite, ← Prod.zero_eq_mk, add_zero, hsum]
  change (∫ q, (fun q => f (fun z => q (x + sqMap (false, false, false) z))) q ∂μ.1) = _
    at htrans
  rw [heq] at htrans
  rw [htrans]
  exact (le_abs_self _).trans ((PlaneTransverseCorrelation.proof n hn β hβ μ hμ
    k (ht.trans htk) s).trans ((PlaneSpinMoments.proof n hn β hβ μ hμ).2.1 htk))

private theorem separated_images (A : Finset (Site 0 0)) (hA : ∀ x ∈ A, 0 ≤ coordInt x.1)
    (t : ℕ) {x y : Site 0 0} (hx : x ∈ A.image (fun z => (-z.1, z.2)))
    (hy : y ∈ A.image (fun z => (z.1 + (t : ZMod 0), z.2))) :
    (t : ℤ) ≤ coordInt y.1 - coordInt x.1 := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hu₀ := hA u hu
  have hv₀ := hA v hv
  change (t : ℤ) ≤ (coordInt v.1 + (t : ℤ)) - (-coordInt u.1)
  omega

private theorem polynomial_moment_comparison {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hn : 3 ≤ n) (hβ : 0 < β) (hμ : IsDyadicPlaneLimit (by omega : 0 < n) β μ)
    (A : Finset (Site 0 0)) (hA : ∀ x ∈ A, 0 ≤ coordInt x.1)
    (p : MvPolynomial (A × Fin n) ℝ) (hmean : (∫ q, Bg.spinPolynomial A p q ∂μ.1) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      reflForm μ.1 (Bg.spinPolynomial A p) (Bg.spinPolynomial A p ∘ shiftOne^[t]) ≤
        C * axialCorr μ.1 t := by
  classical
  obtain ⟨K, hK, hcompare⟩ := plane_polynomial_comparison p.totalDegree
  let D := K / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm p
  have hD : 0 ≤ D := by unfold D rotorCoeffNorm; positivity
  refine ⟨max 1 (D * ((A.card : ℝ) * A.card)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht
  let f (x : Site 0 0) : Site 0 0 := (-x.1, x.2)
  let g (x : Site 0 0) : Site 0 0 := (x.1 + (t : ZMod 0), x.2)
  have hf : Function.Injective f := by
    intro x y h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (neg_injective (congrArg Prod.fst h)) h₂
  have hg : Function.Injective g := by
    intro x y h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) h₂
  obtain ⟨p₁, hd₁, hn₁, hp₁⟩ := polynomial_transport A p hf
  obtain ⟨p₂, hd₂, hn₂, hp₂⟩ := polynomial_transport A p hg
  have hAB : Disjoint (A.image f) (A.image g) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h := separated_images A hA t hx hy
    rw [sub_self] at h
    exact (not_le_of_gt (show 0 < (t : ℤ) by exact_mod_cast ht)) h
  have hc := hcompare n hn β hβ.le μ hμ _ _ hAB p₁ p₂ hd₁ hd₂
  have hleft (q : Ω n) : Bg.spinPolynomial (A.image f) p₁ q =
      Bg.spinPolynomial A p (reflect q) := hp₁ q
  have hright (q : Ω n) : Bg.spinPolynomial (A.image g) p₂ q =
      Bg.spinPolynomial A p (shiftOne^[t] q) := by
    rw [hp₂]
    congr 1
    funext x
    exact (iterate_site t q x).symm
  have hpres : MeasurePreserving (reflect (n := n)) μ.1 μ.1 := by
    change MeasurePreserving (fun q x => q (-x.1, x.2)) μ.1 μ.1
    simpa [sqMap] using DyadicPlaneSpatialSymmetry.proof n (by omega) β μ hμ
      0 (false, true, false)
  have hmean_reflected := integral_preserving hpres
    (Bg.PolyDense.continuous_spinPolynomial A p).measurable
  have hz := hmean_reflected.trans hmean
  simp only [hleft, hright, hz, zero_mul, sub_zero, hn₁, hn₂] at hc
  have hsum : (∑ x ∈ A.image f, ∑ y ∈ A.image g,
      ∫ q, inner ℝ (q x : Amb n) (q y) ∂μ.1) ≤
      ((A.card : ℝ) * A.card) * axialCorr μ.1 t := by
    calc
      _ ≤ ∑ x ∈ A.image f, ∑ _y ∈ A.image g, axialCorr μ.1 t := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        exact correlation_of_separation (hn := hn) hβ hμ ht (separated_images A hA t hx hy)
      _ = _ := by simp [Finset.card_image_of_injective, hf, hg, mul_assoc]
  calc
    _ ≤ |reflForm μ.1 (Bg.spinPolynomial A p) (Bg.spinPolynomial A p ∘ shiftOne^[t])| :=
      le_abs_self _
    _ ≤ _ := hc
    _ ≤ D * (((A.card : ℝ) * A.card) * axialCorr μ.1 t) := mul_le_mul_of_nonneg_left hsum hD
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((PlaneSpinMoments.proof n hn β hβ μ hμ).2.2.1 t)

private theorem moment_nonneg {hn : 0 < n} {β : ℝ} {μ : ProbabilityMeasure (Ω n)}
    (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (t : ℕ) :
    0 ≤ reflForm μ.1 F (F ∘ shiftOne^[t]) := by
  let k := t / 2
  have h : t = k + k + 0 ∨ t = k + k + 1 := by dsimp [k]; omega
  have hp := PlaneCutPositivity.proof n hn β hβ μ hμ _ (halfLocal_iterate hF k)
  rcases h with ht | ht
  · rw [ht, moment_cut hβ hμ hF]
    simpa using hp.1
  · rw [ht, moment_cut hβ hμ hF]
    simpa using hp.2

end ReflectionRayleigh

open ReflectionRayleigh

theorem PlanePolynomialRayleigh.proof : PlanePolynomialRayleigh.Stmt := by
  intro n hn β hβ μ hμ ρ hρ₀ hρ F hF hmean
  have hlocal := halfPolynomial_local hF
  obtain ⟨A, p, hA, rfl⟩ := hF
  obtain ⟨C, hC, hbound⟩ := polynomial_moment_comparison hn hβ hμ A hA p hmean
  have hspin := (PlaneSpinMoments.proof n hn β hβ μ hμ).2.2.1
  have h := rayleigh_of_axial_bound (moment_nonneg hβ.le hμ hlocal) hspin hρ₀.1 hC
    (polynomial_logConvex hβ.le hμ hlocal) (fun j => hbound _ (by omega)) hρ
  simpa using h

end SigmaModel
