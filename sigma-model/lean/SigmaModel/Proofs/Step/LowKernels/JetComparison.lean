module

public import SigmaModel.Proofs.Step.LowKernels.NoiselessJets
public import SigmaModel.Proofs.Step.LowKernels.FormalComparison
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Convert the coefficient comparison into the tested rotation jet budget (L2055–L2060). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical Tools StepEvaluation

/-- Bounds for uniform rotations yield the anchored jet budget on a finite read set
when the anchored rotation sizes on that set are at most one. -/
theorem smoothLe_of_unit_jets {G : Type} [AddCommGroup G] {n r : ℕ} {T : Periods G}
    {u N : ℝ} {Y : G} (P : Finset G) (E : Finset (EdgeOf G)) (f : Config G n → ℝ)
    (hlocal : DependsOn f (P : Set G))
    (hsize : ∀ x ∈ P, u * (1 + (T.graphDist x Y : ℝ)) ^ 8 ≤ 1)
    (h : ∀ V, JetAt r 1 f V N) :
    T.SmoothLe r u Y E f ((r + 1 : ℝ) * N) := by
  refine ⟨fun V _ m A => (h V).1 m A, ?_⟩
  refine ⟨fun _ => N, by simp, ?_⟩
  intro m hm V hV A hA
  let B : Fin m → G → Skew n := fun i x => if x ∈ P then A i x else 0
  have hB (i : Fin m) (x : G) (v : Amb n) :
      ‖Matrix.toEuclideanLin (B i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ 1 * ‖v‖ := by
    by_cases hx : x ∈ P
    · simp only [B, hx, ite_true]
      exact (hA i x v).trans (mul_le_mul_of_nonneg_right (hsize x hx) (norm_nonneg _))
    · simp [B, hx]
  have he : (fun z => f (rotateSpins A z V)) = fun z => f (rotateSpins B z V) := by
    funext z
    apply hlocal
    intro x hx
    simp [rotateSpins, B, show x ∈ P from hx]
  rw [he]
  exact (h V).2 m hm B hB

private theorem mem_plane_ball (X : StepData) (Y x : Lattice) :
    x ∈ Periods.plane.ball X.M' Y ↔ Periods.plane.dist Y x ≤ X.M' := by
  rw [FormalContraction.plane_dist_eq]
  simpa [Periods.ball, Periods.plane] using
    (IntegralBase.planeBall_mem_iff (c := Y) (z := x) (r := X.M'))

private theorem legs_local {n : ℕ} (X : StepData) (Y : Lattice)
    (F : Gram Lattice Lattice) :
    DependsOn (fun v : Config Lattice n => F.eval (X.legs Y v 0))
      (Periods.plane.ball X.M' Y : Set Lattice) := by
  intro v w h
  have hY : Y ∈ Periods.plane.ball X.M' Y := by
    rw [mem_plane_ball, FormalContraction.plane_dist_eq, sub_self]
    simp [euclNorm]
  have hLeg : X.legs Y v 0 = X.legs Y w 0 := by
    funext a
    have he : v Y = w Y := h Y hY
    cases a with
    | pole => simp [StepData.legs, legValue, he]
    | noise x => rfl
    | out z =>
      by_cases hz : z ∈ Periods.plane.ball X.M' Y
      · simp [StepData.legs, legValue, hz, he, h z hz]
      · simp [StepData.legs, legValue, hz]
  exact congrArg (F.eval (n := n)) hLeg

private theorem anchored_scale (X : StepData) {J : ℝ}
    (h : X.IsLarge 48003 J) (hJ : 1024 ≤ J) (Y : Lattice) :
    ∀ x ∈ Periods.plane.ball X.M' Y,
      X.u' * (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ 1 := by
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hbig := h.normal.big
  have hp : X.p ≤ X.big := by unfold StepData.big; linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hp0 : 0 ≤ X.p := zero_le_one.trans h.one_le_p
  have hsmall : J * X.big ^ 9 * X.eps ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hbig (by decide : 9 ≤ 48003)) (by linarith)) hε).trans h.small
  intro x hx
  have hdist := graphDist_le_two_dist Periods.plane x Y
  have hxy := (mem_plane_ball X Y x).mp hx
  rw [ObsEnergy.dist_symm Periods.plane x Y] at hdist
  have hpow : (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 ≤ (2 * X.big) ^ 8 := by
    apply pow_le_pow_left₀ (by positivity)
    have hM : (X.M' : ℝ) ≤ X.M := by exact_mod_cast h.ratioM.1
    unfold StepData.big
    linarith [h.one_le_p]
  have hu : X.u' ≤ 4 * (X.eps * X.p) := by linarith [h.ratioU.2.2, h.window.2]
  calc
    _ ≤ (4 * (X.eps * X.p)) * (2 * X.big)^8 :=
      mul_le_mul hu hpow (by positivity) (by positivity)
    _ ≤ (4 * (X.eps * X.big)) * (2 * X.big)^8 := by gcongr
    _ = 1024 * X.big ^ 9 * X.eps := by ring
    _ ≤ J * X.big ^ 9 * X.eps := by gcongr
    _ ≤ 1 := hsmall

private theorem tail_absorb (X : StepData) {K J : ℝ}
    (h : X.IsLarge 48003 J) (hK : 1 ≤ K) (hKJ : K ≤ J) :
    K * Real.exp (-K⁻¹ * X.M) * X.b ^ 48000 ≤ X.eps ^ 6 := by
  have hb : 0 < X.b := zero_lt_one.trans_le h.normal.strength
  have hJ0 : 0 ≤ J := by linarith
  have hε : X.eps ^ 6 = (X.b ^ 3)⁻¹ := by
    unfold StepData.eps
    rw [inv_pow, show (√X.b)^6 = ((√X.b)^2)^3 by rw [← pow_mul],
      Real.sq_sqrt hb.le]
  rw [hε, ← one_div (X.b ^ 3), le_div_iff₀ (by positivity : 0 < X.b ^ 3)]
  have hi := inv_anti₀ (zero_lt_one.trans_le hK) hKJ
  have he : Real.exp (-K⁻¹ * X.M) ≤ Real.exp (-(X.M : ℝ) / J) := by
    rw [div_eq_mul_inv, mul_comm (-(X.M : ℝ)) J⁻¹]
    exact Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)])
  have hbig : 1 ≤ X.big ^ 48003 := one_le_pow₀ h.normal.big
  calc
    _ = K * X.b ^ 48003 * Real.exp (-K⁻¹ * X.M) := by
      rw [show X.b ^ 48003 = X.b ^ 48000 * X.b ^ 3 by rw [← pow_add]]
      ring
    _ ≤ (J * X.big ^ 48003) * X.b ^ 48003 * Real.exp (-(X.M : ℝ) / J) := by
      apply mul_le_mul _ he (Real.exp_nonneg _) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hKJ.trans (le_mul_of_one_le_right (by linarith) hbig)
    _ ≤ 1 := h.tail

/-- Evaluate all six connected-coefficient errors on the same finite alphabet. -/
theorem jet_comparison (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (K J : ℝ), 1 ≤ K → K ≤ J → 1024 ≤ J →
      X.IsLarge 48003 J → ConnectedCoefficients n X K → ∀ Y : Lattice,
      Periods.plane.SmoothLe 8 X.u' Y (Periods.plane.bondsIn (Periods.plane.ball X.M' Y))
        (fun V : Config Lattice n =>
          ∑ j ∈ Finset.range 6, X.eps ^ j * ((X.shortIn n).lowCoef j Y).eval (X.legs Y V 0) -
            ∑ j ∈ Finset.range 6, X.eps ^ j * ((X.formalIn n).lowCoef j Y).eval (X.legs Y V 0))
        (C * X.eps ^ 6) := by
  obtain ⟨C, hC, hJet⟩ := noiseless_jet_budget n
  refine ⟨54 * C, by linarith, ?_⟩
  intro X K J hK hKJ hJ hLarge hCoeff Y
  let P := Periods.plane.ball X.M' Y
  let E := Periods.plane.bondsIn P
  let N := K * Real.exp (-K⁻¹ * X.M)
  let F (j : ℕ) := (X.shortIn n).lowCoef j Y - (X.formalIn n).lowCoef j Y
  let f (V : Config Lattice n) := ∑ j ∈ Finset.range 6, X.eps ^ j * (F j).eval (X.legs Y V 0)
  have he : (fun V : Config Lattice n =>
      ∑ j ∈ Finset.range 6, X.eps ^ j * ((X.shortIn n).lowCoef j Y).eval (X.legs Y V 0) -
        ∑ j ∈ Finset.range 6,
          X.eps ^ j * ((X.formalIn n).lowCoef j Y).eval (X.legs Y V 0)) = f := by
    funext V
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      unfold F
      rw [noiseless_eval_sub X Y V (low_degree _ _ _) (low_degree _ _ _), mul_sub]
  rw [he]
  have hloc : DependsOn f (P : Set Lattice) := by
    intro v w hw
    exact Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => X.eps ^ j * t)
      (legs_local X Y (F j) hw)
  have hb := hLarge.normal.strength
  have hε : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hε1 : X.eps ≤ 1 := by
    unfold StepData.eps
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb)
  have hsum : ∑ j ∈ Finset.range 6, |X.eps ^ j| ≤ 6 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 6, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [abs_of_nonneg (pow_nonneg hε _)]
        exact pow_le_one₀ hε hε1
      _ = _ := by norm_num
  have hJ' (V : Config Lattice n) : JetAt 8 1 f V (6 * (N * (C * X.b ^ 48000))) := by
    apply jetAt_weighted_sum (Finset.range 6) (fun j => X.eps ^ j)
      (fun j v => (F j).eval (X.legs Y v 0)) (by dsimp [N]; positivity) hsum
    intro j hj _
    exact hJet X hb Y V (F j) N ((low_degree _ _ _).sub (low_degree _ _ _))
      (hCoeff.comparison Y j (Finset.mem_range.mp hj))
  have hSmooth := smoothLe_of_unit_jets P E f hloc (anchored_scale X hLarge hJ Y) hJ'
  refine ⟨hSmooth.1, jetLe_mono hSmooth.2 ?_⟩
  have hTail := tail_absorb X hLarge hK hKJ
  rw [show ((8 : ℕ) : ℝ) + 1 = 9 by norm_num]
  rw [show (9 : ℝ) * (6 * (N * (C * X.b ^ 48000))) =
    54 * C * (N * X.b ^ 48000) by ring]
  exact mul_le_mul_of_nonneg_left hTail (by positivity)

end SigmaModel.LowKernelEstimates
