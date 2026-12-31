module

public import SigmaModel.Proofs.Step.LowExpansion.CoefficientBounds
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientJets
public import SigmaModel.Proofs.Step.LowExpansion.FactorSizes

/-! Sizes of the two evaluated formal truncations needed for LowExpansionParts
(L1949–L1960, L2038–L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

theorem smoothLe_mono_real {G : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {Y : G} {E : Finset (EdgeOf G)}
    {f : Config G n → ℝ} {N M : ℝ} (hf : T.SmoothLe r u Y E f N) (hle : N ≤ M) :
    T.SmoothLe r u Y E f M := by
  obtain ⟨hs, a, ha, hj⟩ := hf
  exact ⟨hs, a, ha.trans hle, hj⟩

theorem smoothLe_mul_const {G : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {Y : G} {E : Finset (EdgeOf G)}
    {f : Config G n → ℝ} {N : ℝ} (hf : T.SmoothLe r u Y E f N) (a : ℝ) :
    T.SmoothLe r u Y E (fun v => a * f v) (|a| * N) :=
  ⟨fun v hv j A => contDiffAt_const.mul (hf.1 v hv j A),
    by simpa only [Real.norm_eq_abs] using Tools.jetLe_const_mul a hf.2 hf.1⟩

theorem smoothLe_sum_real {G ι : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {Y : G} {E : Finset (EdgeOf G)}
    (S : Finset ι) (f : ι → Config G n → ℝ) (N : ι → ℝ)
    (hf : ∀ i ∈ S, T.SmoothLe r u Y E (f i) (N i)) :
    T.SmoothLe r u Y E (fun v => ∑ i ∈ S, f i v) (∑ i ∈ S, N i) :=
  ⟨fun v hv j A => ContDiffAt.sum fun i hi => (hf i hi).1 v hv j A,
    Tools.jetLe_sum S (fun i hi => (hf i hi).2) (fun i hi => (hf i hi).1)⟩

theorem eps_properties (X : StepData) (hb : 1 ≤ X.b) :
    0 < X.eps ∧ X.eps ≤ 1 ∧ X.eps ^ 2 = X.b⁻¹ ∧ X.eps ^ (-2 : ℤ) = X.b := by
  have hp : 0 < X.b := zero_lt_one.trans_le hb
  have he : X.eps ^ 2 = X.b⁻¹ := by simp [StepData.eps, inv_pow, Real.sq_sqrt hp.le]
  refine ⟨by unfold StepData.eps; positivity, ?_, he, ?_⟩
  · unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  · rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
    rw [zpow_ofNat, he, inv_inv]

private theorem tail_absorb (X : StepData) {J K : ℝ} (hX : X.IsLarge 9 J)
    (hK : 1 ≤ K) (hKJ : K ≤ J) :
    K * Real.exp (-K⁻¹ * X.M) * X.b ^ 2 ≤ 1 := by
  have hb := hX.normal.strength
  have hb0 : 0 ≤ X.b := zero_le_one.trans hb
  have hJ0 : 0 ≤ J := zero_le_one.trans (hK.trans hKJ)
  have hbig := hX.normal.big
  have hKe := inv_anti₀ (zero_lt_one.trans_le hK) hKJ
  have hexp : Real.exp (-K⁻¹ * X.M) ≤ Real.exp (-(X.M : ℝ) / J) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hKe (Nat.cast_nonneg (α := ℝ) X.M)]
  calc
    _ ≤ J * (Real.exp (-(X.M : ℝ) / J)) * X.b ^ 9 := by
      exact mul_le_mul
        (mul_le_mul hKJ hexp (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hKJ)))
        (pow_le_pow_right₀ hb (show 2 ≤ 9 by decide)) (pow_nonneg hb0 _) (by positivity)
    _ = J * X.b ^ 9 * Real.exp (-(X.M : ℝ) / J) := by ring
    _ ≤ J * X.big ^ 9 * X.b ^ 9 * Real.exp (-(X.M : ℝ) / J) := by
      gcongr
      exact le_mul_of_one_le_right (zero_le_one.trans (hK.trans hKJ)) (one_le_pow₀ hbig)
    _ ≤ 1 := hX.tail

private theorem scaled_small (X : StepData) {J K : ℝ} (hX : X.IsLarge 9 J)
    (hK : 1 ≤ K) (hKJ : K ≤ J) (j : ℕ) :
    X.eps ^ ((j : ℤ) - 2) * (K * Real.exp (-K⁻¹ * X.M)) ≤ X.eps ^ 2 := by
  obtain ⟨hε, hε1, hε2, hεn⟩ := eps_properties X hX.normal.strength
  have hb := zero_lt_one.trans_le hX.normal.strength
  calc
    _ ≤ X.eps ^ (-2 : ℤ) * (K * Real.exp (-K⁻¹ * X.M)) :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right_of_le_one₀ hε hε1 (by omega))
        (by positivity)
    _ = X.b * (K * Real.exp (-K⁻¹ * X.M)) := by rw [hεn]
    _ ≤ X.eps ^ 2 := by
      rw [hε2]
      rw [← one_div X.b]
      apply (le_div_iff₀ hb).mpr
      have ht := tail_absorb X hX hK hKJ
      nlinarith only [ht]

/-- The two formal sizes at the same calm noise and geometry as the Taylor remainder. -/
theorem formal_sizes (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun m K X₀ =>
      let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0, 0, 0⟩
      ∀ Y B, ∀ Z ∈ X.calm B K,
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let formal := fun (N : ℕ) (V : Config Lattice n) =>
          ∑ j ∈ Finset.range N, X₀.eps ^ ((j : ℤ) - 2) *
            (PowerSeries.coeff j ((X₀.shortIn n).exponentAt Y)).eval
              (X₀.legs Y V (X.noiseField B Z))
        Periods.plane.SmoothLe 8 X₀.u' Y E (formal 6)
          (K * X₀.eps ^ 2 * X₀.big ^ m) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => formal 8 V - formal 6 V)
          (K * X₀.eps ^ 4 * X₀.big ^ m) := by
  obtain ⟨C, hC, hjet⟩ := coefficient_smoothLe n
  obtain ⟨L₀, h⟩ := (uniform_exponent_coefficients n Cl hn hCl).exists_from
  let L := max L₀ 2
  have hL : 2 ≤ L := le_max_right _ _
  let Knew : ℕ → ℝ → ℝ := fun _ K => 54 * K * C ^ 12000
  have hKnew (m : ℕ) (K : ℝ) (hK : 1 ≤ K) : K ≤ Knew m K := by
    dsimp [Knew]
    have hp := one_le_pow₀ (n := 12000) hC
    nlinarith [mul_le_mul_of_nonneg_right hp (zero_le_one.trans hK)]
  apply UniformlyFrom.toUniformly
  refine UniformlyFrom.step hLarge hn hL (h.raise (le_max_left _ _))
    (fun _ => 9) (fun _ => 108000) (fun _ K => max K (4 * (3 : ℝ)^8)) Knew
    (fun m K hK => hK.trans (hKnew m K hK)) ?_
  intro m K X₀ hK hX hcoeff
  let J := max 1 (max K (4 * (3 : ℝ)^8))
  have hKJ : K ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : 4 * (3 : ℝ)^8 ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  have hK' := hK.trans (hKnew m K hK)
  obtain ⟨hε, hε1, _, _⟩ := eps_properties X₀ hX.normal.strength
  intro X Y B Z hZ E formal
  let F := fun j => PowerSeries.coeff j ((X₀.shortIn n).exponentAt Y)
  let f := fun (j : ℕ) V => X₀.eps ^ ((j : ℤ) - 2) *
    (F j).eval (X₀.legs Y V (X.noiseField B Z))
  let P := (C * X₀.big ^ 9) ^ (4 * (3000 : ℕ))
  have hP0 : 0 ≤ P := by
    dsimp [P]
    exact pow_nonneg (mul_nonneg (zero_le_one.trans hC)
      (pow_nonneg (zero_le_one.trans hX.normal.big) _)) _
  have hterm (j : ℕ) (hj : j < 6) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (f j) (9 * K * X₀.eps ^ 2 * P) := by
    let N := if j < 4 then K * Real.exp (-K⁻¹ * X₀.M) else K
    have hN : (F j).NormLe (fun _ => 1) N := by
      dsimp [N, F]
      split
      · exact hcoeff.small Y j (by assumption)
      · exact hcoeff.norm Y j (by omega)
    have hJt := hjet X₀ J hX hJ Y B Z (Knew m K) hK' hZ (F j) 3000 N
      (StepEvaluation.exponent_degree _ _ _) hN
    have hh := smoothLe_mul_const hJt (X₀.eps ^ ((j : ℤ) - 2))
    apply smoothLe_mono_real hh
    rw [abs_of_nonneg (zpow_nonneg hε.le _)]
    have hle : X₀.eps ^ ((j : ℤ) - 2) * N ≤ K * X₀.eps ^ 2 := by
      by_cases hs : j < 4
      · dsimp [N]
        rw [ite_eq_left hs]
        exact (scaled_small X₀ hX hK hKJ j).trans
          (le_mul_of_one_le_left (by positivity) hK)
      · dsimp [N]
        rw [ite_eq_right hs]
        have hpow : X₀.eps ^ ((j : ℤ) - 2) ≤ X₀.eps ^ 2 := by
          exact_mod_cast zpow_le_zpow_right_of_le_one₀ hε hε1
            (show (2 : ℤ) ≤ (j : ℤ) - 2 by omega)
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hK)
    change X₀.eps ^ ((j : ℤ) - 2) * (9 * N * P) ≤ 9 * K * X₀.eps ^ 2 * P
    calc
      _ = 9 * (X₀.eps ^ ((j : ℤ) - 2) * N) * P := by ring
      _ ≤ 9 * (K * X₀.eps ^ 2) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hP0
      _ = _ := by ring
  have hterm4 (j : ℕ) (hj : j = 6 ∨ j = 7) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (f j) (9 * K * X₀.eps ^ 4 * P) := by
    have hJt := hjet X₀ J hX hJ Y B Z (Knew m K) hK' hZ (F j) 3000 K
      (StepEvaluation.exponent_degree _ _ _) (hcoeff.norm Y j (by omega))
    have hh := smoothLe_mul_const hJt (X₀.eps ^ ((j : ℤ) - 2))
    apply smoothLe_mono_real hh
    rw [abs_of_nonneg (zpow_nonneg hε.le _)]
    have hpow : X₀.eps ^ ((j : ℤ) - 2) ≤ X₀.eps ^ 4 := by
      exact_mod_cast zpow_le_zpow_right_of_le_one₀ hε hε1
        (show (4 : ℤ) ≤ (j : ℤ) - 2 by omega)
    change X₀.eps ^ ((j : ℤ) - 2) * (9 * K * P) ≤ 9 * K * X₀.eps ^ 4 * P
    calc
      _ ≤ X₀.eps ^ 4 * (9 * K * P) := mul_le_mul_of_nonneg_right hpow (mul_nonneg
          (by positivity) hP0)
      _ = _ := by ring
  have hsum := smoothLe_sum_real (Finset.range 6) f (fun _ => 9*K*X₀.eps^2*P)
    (fun j hj => hterm j (Finset.mem_range.mp hj))
  have hP : P = C ^ 12000 * X₀.big ^ 108000 := by
    dsimp [P]
    rw [mul_pow, ← pow_mul]
  refine ⟨?_, ?_⟩
  · change Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => ∑ j ∈ Finset.range 6, f j V)
      (Knew m K * X₀.eps ^ 2 * X₀.big ^ 108000)
    apply smoothLe_mono_real hsum
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hP]
    dsimp [Knew]
    generalize C^12000 = c
    generalize X₀.big^108000 = b
    ring_nf
    exact le_rfl
  · have hsum4 := smoothLe_add (hterm4 6 (Or.inl rfl)) (hterm4 7 (Or.inr rfl))
    have he : (fun V => formal 8 V - formal 6 V) = fun V => f 6 V + f 7 V := by
      funext V
      change (∑ j ∈ Finset.range 8, f j V) - (∑ j ∈ Finset.range 6, f j V) = _
      rw [show 8 = 7 + 1 by decide, Finset.sum_range_succ, show 7 = 6 + 1 by decide,
        Finset.sum_range_succ]
      ring
    rw [he]
    apply smoothLe_mono_real hsum4
    rw [hP]
    dsimp [Knew]
    have hpos : 0 ≤ K * C^12000 * X₀.eps^4 * X₀.big^108000 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hK)
        (pow_nonneg (zero_le_one.trans hC) _)) (pow_nonneg hε.le _))
        (pow_nonneg (zero_le_one.trans hX.normal.big) _)
    generalize C^12000 = c at hpos ⊢
    generalize X₀.big^108000 = b at hpos ⊢
    nlinarith only [hpos]

end SigmaModel.LowExpansionAux
