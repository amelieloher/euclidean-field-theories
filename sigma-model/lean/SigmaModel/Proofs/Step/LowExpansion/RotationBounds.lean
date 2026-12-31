module

public import SigmaModel.Proofs.Step.LowExpansion.RotationComparison

/-! Anchored rotation jets of the actual short error and the fourth-order factor
(L2038–L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical LiftFlatScore

theorem jet_test_of_parameter {m : ℕ} {f : (Fin m → ℝ) → ℝ} {A : ℝ}
    (h : LiftFlatScore.JetAt 8 f 0 A) (hm : m ≤ 8) :
    ‖iteratedFDeriv ℝ m f 0 (fun i => Pi.single i 1)‖ ≤ A := by
  have hh := (iteratedFDeriv ℝ m f 0).le_opNorm (fun i => Pi.single i (1:ℝ))
  exact hh.trans (by simpa only [Pi.norm_single,norm_one,Finset.prod_const,one_pow,mul_one]
    using (h.norm_le m hm))

theorem uniform_rotation_bounds (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X₀ : StepData) (K J : ℝ) (k : ℕ)
      (_P : PlaneInputs n X₀ K), 1 ≤ K → X₀.IsLarge k J → 54 ≤ k →
      1000*(K+2) ≤ J → 4*(3:ℝ)^8 ≤ J → 100*(C*K)^6 ≤ J →
      let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
      ∀ Y B, Periods.plane.ball X₀.M' Y ⊆ B → ∀ Z ∈ X.calm B K,
        let E := Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y)
        let R := C*K*X₀.big^9
        let tail := (X₀.eps^2)⁻¹ * (3*Real.exp (-K⁻¹*(X₀.M/1000))*K) * R^18000050
        Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
          windowFactor Y B Z 0 V + windowFactor Y B Z 1 V - cutFormalValue Y B Z V)
          (9*((Nat.factorial 8:ℝ)*(9*R^18000050*X₀.eps^6)+tail)) ∧
        Periods.plane.SmoothLe 8 X₀.u' Y E (windowFactor Y B Z 1)
          (9*((Nat.factorial 8:ℝ)*(9*R^18000050*X₀.eps^4)+tail)) := by
  obtain ⟨C₁,hC₁,hcomp⟩ := uniform_parameter_compositions n
  obtain ⟨C₂,hC₂,hleg⟩ := WindowRetained.common_leg_path_jet n 16
  let D := 4*((3:ℝ)^8+8)+1
  let C := C₁ + C₂*D + 1
  have hD : 1 ≤ D := by norm_num [D]
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (zero_le_one.trans hC₂) (zero_le_one.trans hD)]
  refine ⟨C,hC,?_⟩
  intro X₀ K J k P hK hX hk hJ hJ' hJ'' X Y B hB Z hZ E R tail
  have hbig := hX.normal.big
  have hCR : C ≤ R := by
    dsimp [R]
    exact (le_mul_of_one_le_right (zero_le_one.trans hC) hK).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbig))
  have hKR : K ≤ R := by
    dsimp [R]
    exact (le_mul_of_one_le_left (zero_le_one.trans hK) hC).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbig))
  have hDR : D*X₀.big^9 ≤ R := by
    dsimp [R,C]
    have hCD : D ≤ C₂*D := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₂ (zero_le_one.trans hD)
    have hh : D ≤ C₁ + C₂*D + 1 := by linarith
    exact mul_le_mul_of_nonneg_right (hh.trans (le_mul_of_one_le_right
      (le_trans (zero_le_one.trans hD) hh) hK)) (by positivity)
  have hsmall : X₀.eps * R^6 ≤ 1/100 := by
    have hJpos : 0 < J := by linarith [hJ]
    calc
      _ = (C*K)^6*X₀.big^54*X₀.eps := by dsimp [R]; rw [mul_pow,← pow_mul]; ring
      _ ≤ (J/100)*X₀.big^k*X₀.eps :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (pow_le_pow_right₀ hbig hk)
            (pow_nonneg (zero_le_one.trans hbig) _) (by positivity)) (large_eps_pos hX).le
      _ = (1/100)*(J*X₀.big^k*X₀.eps) := by ring
      _ ≤ _ := by linarith [hX.small]
  have hk' : 9 ≤ k := by omega
  let α := rotationScale X₀
  obtain ⟨hα,hα1,hsize⟩ := rotation_scale_estimate X₀ hX hk' hJ'
  let N₁ := (Nat.factorial 8:ℝ)*(9*R^18000050*X₀.eps^6)+tail
  let N₂ := (Nat.factorial 8:ℝ)*(9*R^18000050*X₀.eps^4)+tail
  let f := fun V => windowFactor Y B Z 0 V + windowFactor Y B Z 1 V - cutFormalValue Y B Z V
  let g := windowFactor Y B Z 1
  have hs (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u')
      (m : ℕ) (A : Fin m → Lattice → Skew n) :
      ContDiffAt ℝ 8 (fun z => f (rotateSpins A z V)) 0 ∧
        ContDiffAt ℝ 8 (fun z => g (rotateSpins A z V)) 0 := by
    obtain ⟨Rm,hRm,hm⟩ := finite_leg_jets V Z hK (zero_le_one.trans hX.one_le_p) hZ m A
    obtain ⟨Cm,hCm,hcompm⟩ := parameter_compositions (E := ℝ × (Fin m → ℝ)) n 16
    let Rm' := max K (max Rm Cm)
    have hh := rotation_comparison P hK hX hJ hk' Y B Z hZ hB R hKR hDR hsmall V hV m A
      Rm' (le_max_left _ _) (hcompm Rm' ((le_max_right _ _).trans (le_max_right _ _)))
      (fun a => (hm a).mono ((le_max_left _ _).trans (le_max_right _ _)))
    exact ⟨hh.1.smooth,hh.2.smooth⟩
  have htest (V : Config Lattice n) (hV : ∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X₀.u')
      (m : ℕ) (hm : m ≤ 8) (A : Fin m → Lattice → Skew n)
      (hA : ∀ j z v, ‖Matrix.toEuclideanLin (A j z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X₀.u'*(1+(Periods.plane.graphDist z Y:ℝ))^8*‖v‖) :
      ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z V)) 0 (fun i => Pi.single i 1)‖ ≤ N₁ ∧
      ‖iteratedFDeriv ℝ m (fun z => g (rotateSpins A z V)) 0 (fun i => Pi.single i 1)‖ ≤ N₂ := by
    have hy : Y ∈ Periods.plane.ball X₀.M' Y := by
      simpa [Periods.ball,Periods.plane] using
        ExpLocalTerms.centre_mem_ball Y (Nat.cast_nonneg (α := ℝ) X₀.M')
    have hA' (z : Lattice) (hz : z ∈ insert Y (Periods.plane.ball X₀.M' Y))
        (j : Fin m) (v : Amb n) :
        ‖Matrix.toEuclideanLin (A j z : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ α*‖v‖ := by
      have hz' : z ∈ Periods.plane.ball X₀.M' Y := by
        simpa [hy] using hz
      exact (hA j z v).trans (mul_le_mul_of_nonneg_right (hsize Y z hz') (norm_nonneg _))
    have hcscale : X₀.eps⁻¹*(8*X₀.u'*X₀.M'+α) ≤ D*X₀.big^9 := by
      calc
        _ = X₀.eps⁻¹*commonChordBudget X₀ := by simp [α,commonChordBudget,add_comm]
        _ ≤ _ := (common_chord_scale X₀ hX).trans
          (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity))
    have hlegR := hleg X₀ Y V (X.noiseField B Z) m A α (8*X₀.u'*X₀.M') (D*X₀.big^9)
      hm hα hα1 (by positivity [hX.ratioU.1.le.trans hX.ratioU.2.1])
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hbig))
      hcscale (common_chord_read X₀ hX Y V hV) hA' (fun z => by
          have hp := calm_noise_norm X B hK (zero_le_one.trans hX.one_le_p) Z hZ z
          exact hp.trans (by
            have hh : X₀.p ≤ X₀.big := by
              unfold StepData.big
              linarith [Nat.cast_nonneg (α := ℝ) X₀.M]
            have hb9 : X₀.big ≤ X₀.big^9 := by
              simpa using pow_le_pow_right₀ hbig (by decide : 1 ≤ 9)
            exact hh.trans (hb9.trans (le_mul_of_one_le_left (by positivity) hD))))
    have hleg' (a : Leg Lattice Lattice) := (hlegR a).mono (show C₂*(D*X₀.big^9) ≤ R by
      have hc : C₂*D ≤ C := by dsimp [C]; linarith
      calc
        _ = C₂*D*X₀.big^9 := by ring
        _ ≤ C*X₀.big^9 := mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ R := by
          dsimp [R]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (zero_le_one.trans hC) hK) (by positivity))
    have hC₁C : C₁ ≤ C := by
      dsimp [C]
      nlinarith [mul_nonneg (zero_le_one.trans hC₂) (zero_le_one.trans hD)]
    have hh := rotation_comparison P hK hX hJ hk' Y B Z hZ hB R hKR hDR hsmall V hV m A
      R hKR (hcomp m hm R (hC₁C.trans hCR)) hleg'
    exact ⟨jet_test_of_parameter hh.1 hm,jet_test_of_parameter hh.2 hm⟩
  refine ⟨⟨fun V hV m A => (hs V hV m A).1,⟨fun _ => N₁,?_,?_⟩⟩,
    ⟨fun V hV m A => (hs V hV m A).2,⟨fun _ => N₂,?_,?_⟩⟩⟩
  · simp [Finset.sum_const,nsmul_eq_mul]
    exact le_rfl
  · intro m hm V hV A hA
    exact (htest V hV m hm A hA).1
  · simp [Finset.sum_const,nsmul_eq_mul]
    exact le_rfl
  · intro m hm V hV A hA
    exact (htest V hV m hm A hA).2

end SigmaModel.LowExpansionAux
