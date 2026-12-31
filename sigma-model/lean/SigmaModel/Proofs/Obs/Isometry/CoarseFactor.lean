module

public import SigmaModel.Proofs.Obs.Isometry.FactorSymmetry
public import SigmaModel.Proofs.Obs.Isometry.CurlBounds
public import SigmaModel.Proofs.Obs.Isometry.EdgeInverse

/-!
# Uniform two-sided curl division for a translation-invariant coarse defect
(Isometry, L990–L993).
-/

public section

namespace SigmaModel.ObsIsometry

open ObsFold ObsEdgeLift

local infixr:75 " ⬝ " => kerMul
local postfix:max "ᵀ" => kerT

private theorem formDist_reflect {f g : Lattice → ℝ} {a B : ℝ}
    (h : FormDistLe f g a B) : FormDistLe (fun z => f (-z)) (fun z => g (-z)) a B := by
  intro S
  have he := h (S.map (Equiv.neg Lattice).toEmbedding)
  simpa only [Finset.sum_map, Equiv.toEmbedding_apply, Equiv.neg_apply, euclNorm_neg] using he

/-- The row budget of a displacement kernel is the coefficient budget. -/
theorem scalar_kernel_bound {f : Lattice → ℝ} {a B : ℝ} (h : FormDistLe f 0 a B) :
    KernelLe (fun x y : Lattice => euclNorm (x - y)) a (convKer f) B B := by
  classical
  have hf : Summable (fun z => Real.exp (a * euclNorm z) * |f z|) :=
    summable_of_sum_le (fun _ => by positivity) (by simpa only [FormDistLe, Pi.zero_apply,
      sub_zero] using h)
  have hs : (∑' z, Real.exp (a * euclNorm z) * |f z|) ≤ B :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) (by simpa only [FormDistLe, Pi.zero_apply,
      sub_zero] using h)
  constructor
  · intro x
    let E := Equiv.subRight x
    have he (y : Lattice) : euclNorm (x - y) = euclNorm (E y) := euclNorm_sub_comm x y
    simp only [convKer, Real.norm_eq_abs, he]
    change Summable ((fun z => Real.exp (a * euclNorm z) * |f z|) ∘ E) ∧
      (∑' y, ((fun z => Real.exp (a * euclNorm z) * |f z|) ∘ E) y) ≤ B
    exact ⟨E.summable_iff.mpr hf, (E.tsum_eq _).trans_le hs⟩
  · intro y
    let E : Lattice ≃ Lattice := (Equiv.neg _).trans (Equiv.addRight y)
    have he (x : Lattice) : E x = y - x := by
      change -x + y = y - x; abel
    have he' (x : Lattice) : euclNorm (x - y) = euclNorm (E x) := by
      rw [he, euclNorm_sub_comm]
    simp only [convKer, Real.norm_eq_abs, he', ← he]
    change Summable ((fun z => Real.exp (a * euclNorm z) * |f z|) ∘ E) ∧
      (∑' x, ((fun z => Real.exp (a * euclNorm z) * |f z|) ∘ E) x) ≤ B
    exact ⟨E.summable_iff.mpr hf, (E.tsum_eq _).trans_le hs⟩

/-- A scalar displacement kernel with one finite row tag. -/
theorem tagged_scalar_bound {f : Fin 2 → Lattice → ℝ} {a B : ℝ}
    (h : ∀ i, FormDistLe (f i) 0 a B) :
    KernelLe (fun (e : EdgeOf Lattice) y => euclNorm (e.1 - y)) a
      (fun e y => f e.2 (y - e.1)) B (2 * B) := by
  constructor
  · intro e
    exact (scalar_kernel_bound (h e.2)).1 e.1
  · intro y
    let w (p : Lattice × Fin 2) :=
      Real.exp (a * euclNorm (p.1 - y)) * ‖f p.2 (y - p.1)‖
    let E := Equiv.prodComm (Fin 2) Lattice
    have hs : Summable (w ∘ E) :=
      (summable_prod_of_nonneg (fun _ => by dsimp [w, E]; positivity)).mpr
        ⟨fun i => ((scalar_kernel_bound (h i)).2 y).1, Summable.of_finite⟩
    refine ⟨E.summable_iff.mp hs, ?_⟩
    change (∑' p, w p) ≤ _
    rw [← E.tsum_eq]
    change (∑' p, (w ∘ E) p) ≤ _
    rw [hs.tsum_prod, tsum_fintype, Fin.sum_univ_two]
    have hh := add_le_add ((scalar_kernel_bound (h 0)).2 y).2
      ((scalar_kernel_bound (h 1)).2 y).2
    change (∑' z, (w ∘ E) (0, z)) + (∑' z, (w ∘ E) (1, z)) ≤ _ at hh
    simpa only [two_mul] using hh

theorem edge_divergence_zero {β : EdgeCoef} {a B : ℝ} (ha : 0 ≤ a)
    (hβ : β.DistLe 0 a B) (hz : edgeKer β ⬝ gradKer unitStep = 0) :
    ∀ i z, β (z - unitStep 0) i 0 - β z i 0 +
      β (z - unitStep 1) i 1 - β z i 1 = 0 := by
  intro i z
  have h := congrArg kerT hz
  rw [transpose_mul] at h
  have he := congrFun (congrFun h z) (0, i)
  rw [grad_transpose_apply (kernel_abs ha hβ).transpose, Fin.sum_univ_two] at he
  simp only [kerT, edgeKer, sub_zero, Pi.zero_apply] at he
  linarith only [he]

/-- A single scalar factor function for all exponentially bounded symmetric
transverse edge kernels, together with its fixed-rate difference estimate. -/
theorem coarse_curl_factor (a : ℝ) (ha : 0 < a) :
    ∃ (D : EdgeCoef → Lattice → ℝ) (b C : ℝ), 0 < b ∧ 0 < C ∧
      (∀ B β, β.DistLe 0 a B → (edgeKer β)ᵀ = edgeKer β →
        edgeKer β ⬝ gradKer unitStep = 0 →
        FormDistLe (D β) 0 b (C * B) ∧
          edgeKer β = curlKerᵀ ⬝ (convKer (D β) ⬝ curlKer)) ∧
      ∀ B β β', (∃ M, β.DistLe 0 a M) → (∃ M, β'.DistLe 0 a M) →
        β.DistLe β' a B → FormDistLe (D β) (D β') b (C * B) := by
  obtain ⟨D₁, b₁, C₁, hb₁, hC₁, hD₁, hd₁⟩ := row_curl_division a ha
  obtain ⟨D₂, b, C₂, hb, hC₂, hD₂, hd₂⟩ := row_curl_division b₁ hb₁
  let f (β : EdgeCoef) (i : Fin 2) := D₁ (fun z j => β z i j)
  let R (β : EdgeCoef) (z : Lattice) (i : Fin 2) := f β i (-z)
  let D (β : EdgeCoef) (z : Lattice) := D₂ (R β) (-z)
  refine ⟨D, b, C₂ * C₁, hb, by positivity, ?_, ?_⟩
  · intro B β hβ hs hz
    have h₁ i := hD₁ B (fun z j => β z i j) (entry_dist hβ i)
      (edge_divergence_zero ha.le hβ hz i)
    let J (e : EdgeOf Lattice) (y : Lattice) := f β e.2 (y - e.1)
    have hJ : J ⬝ curlKer = edgeKer β := by
      funext e f'
      rw [curl_right]
      have h := (h₁ e.2).2 (f'.1 - e.1)
      have he (i : Fin 2) : f'.1 - unitStep i - e.1 = f'.1 - e.1 - unitStep i := by abel
      rcases f' with ⟨y, i⟩
      fin_cases i
      · change J e y - J e (y - unitStep 1) = β (y - e.1) e.2 0
        exact (h.1.trans (by simp only [J, he, f])).symm
      · change J e (y - unitStep 0) - J e y = β (y - e.1) e.2 1
        exact (h.2.trans (by simp only [J, he, f])).symm
    have hJabs : AbsBound J := AbsBound.of_weighted hb₁.le
      (fun _ _ => Real.sqrt_nonneg _) (tagged_scalar_bound fun i => (h₁ i).1)
    have hDabs := ObsTorus.grad_abs.transpose
    have hzT : (gradKer unitStep)ᵀ ⬝ edgeKer β = 0 := by
      have he := congrArg kerT hz
      rwa [transpose_mul, hs] at he
    have hJzero : (gradKer unitStep)ᵀ ⬝ J = 0 := by
      apply curl_factor_unique
        (fun x => ((hDabs.mul hJabs).2.row x).of_norm) (fun _ => summable_zero)
      rw [kerMul_assoc hDabs hJabs curl_abs, hJ, hzT]
      change 0 = (0 : Lattice → Lattice → ℝ) ⬝ curlKer
      rw [kernel_zero_mul]
    have hz' : Jᵀ ⬝ gradKer unitStep = 0 := by
      have he := congrArg kerT hJzero
      rwa [transpose_mul, transpose_transpose] at he
    have hzero (z : Lattice) : R β (z - unitStep 0) 0 - R β z 0 +
        R β (z - unitStep 1) 1 - R β z 1 = 0 := by
      have he := congrArg kerT hz'
      rw [transpose_mul, transpose_transpose] at he
      have hh := congrFun (congrFun he z) 0
      rw [grad_transpose_apply hJabs, Fin.sum_univ_two] at hh
      simp only [J, R, Pi.zero_apply, zero_sub, kerT] at hh ⊢
      linarith only [hh]
    have h₂ := hD₂ (C₁ * B) (R β)
      (fun i => formDist_reflect (f := f β i) ((h₁ i).1)) hzero
    have h₂b := formDist_reflect h₂.1
    rw [show (fun z : Lattice => (0 : Lattice → ℝ) (-z)) = 0 from rfl] at h₂b
    refine ⟨by simpa only [D, mul_assoc] using h₂b, ?_⟩
    have h₂eq : kerMul (kerT (convKer (D β))) curlKer = Jᵀ := by
      funext y e
      rw [curl_right]
      have h := h₂.2 (e.1 - y)
      have he (i : Fin 2) : e.1 - unitStep i - y = e.1 - y - unitStep i := by abel
      have he' (z : Lattice) : D β (-z) = D₂ (R β) z := by simp [D]
      rcases e with ⟨x, i⟩
      fin_cases i
      · change D β (y - x) - D β (y - (x - unitStep 1)) = f β 0 (y - x)
        have ha : y - x = -(x - y) := by abel
        have hb' : y - (x - unitStep 1) = -(x - y - unitStep 1) := by abel
        rw [ha, hb', he', he']
        exact h.1.symm
      · change D β (y - (x - unitStep 0)) - D β (y - x) = f β 1 (y - x)
        have ha : y - x = -(x - y) := by abel
        have hb' : y - (x - unitStep 0) = -(x - y - unitStep 0) := by abel
        rw [ha, hb', he', he']
        exact h.2.symm
    have h₂trans := congrArg kerT h₂eq
    rw [transpose_mul, transpose_transpose, transpose_transpose] at h₂trans
    have hA := AbsBound.of_weighted hb.le (fun _ _ => Real.sqrt_nonneg _)
      (scalar_kernel_bound (formDist_reflect h₂.1))
    rw [← hJ, ← h₂trans, kerMul_assoc curl_abs.transpose hA curl_abs]
  · intro B β β' hβ hβ' hd
    obtain ⟨M, hβ⟩ := hβ
    obtain ⟨M', hβ'⟩ := hβ'
    have hdiff₁ i :=
      hd₁ B (fun z j => β z i j) (fun z j => β' z i j)
        ⟨M, entry_dist hβ i⟩ ⟨M', entry_dist hβ' i⟩ (entry_dist hd i)
    have hzero : ∀ (i : Fin 2), FormDistLe (fun z : Lattice => (0 : ℝ)) 0 a 0 := by
      intro i S; simp
    have hz₁ := (hD₁ 0 (fun _ _ => 0) hzero (fun z => by simp)).1
    have hbound₁ (A : EdgeCoef) (N : ℝ) (hA : A.DistLe 0 a N) (i : Fin 2) :
        FormDistLe (f A i) 0 b₁ (C₁ * N) := by
      have hh := hd₁ N (fun z j => A z i j) (fun _ _ => 0)
        ⟨N, entry_dist hA i⟩ ⟨0, hzero⟩ (by simpa using entry_dist hA i)
      intro S
      have hDzero : ∀ z, D₁ (fun _ _ => 0) z = 0 := by
        intro z
        have h := hz₁ {z}
        simp only [Finset.sum_singleton, Pi.zero_apply, sub_zero, mul_zero] at h
        by_contra hn
        exact (not_lt_of_ge h) (mul_pos (Real.exp_pos _) (abs_pos.mpr hn))
      simpa only [FormDistLe, hDzero, Pi.zero_apply, sub_zero, f] using hh S
    have h := hd₂ (C₁ * B) (R β) (R β')
      ⟨C₁ * M, fun i => formDist_reflect (hbound₁ β M hβ i)⟩
      ⟨C₁ * M', fun i => formDist_reflect (hbound₁ β' M' hβ' i)⟩
      (fun i => formDist_reflect (hdiff₁ i))
    simpa only [D, mul_assoc] using formDist_reflect h

end SigmaModel.ObsIsometry
