module

public import SigmaModel.Proofs.Step.WindowRetained.NearWindowJets
public import SigmaModel.Proofs.Step.WindowRetained.CommonFormalShift
public import SigmaModel.Proofs.Step.WindowRetained.ScaleAbsorb

/-! Sum the exponentially small omitted-leg errors for the six retained terms,
LowWindowRetainedBound, L2040–L2055. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux WindowTail FormalBoundsEstimates StepEvaluation

theorem near_window_sum (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X₀ : StepData) (K J : ℝ) (s : ℕ), 1 ≤ K → X₀.IsLarge s J →
      108000 ≤ s → 8*K ≤ J → 9*C^12000*K ≤ J → 4*(3:ℝ)^8 ≤ J →
      ∀ q c B₀ N, K⁻¹ ≤ q → N ≤ K → TailBounds (X₀.shortIn n) 3000 q c B₀ N →
      ∀ Y o B (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ),
      Z ∈ (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).calm B K →
      ∀ L : Finset (Leg Lattice Lattice),
      (∀ a ∉ L, (X₀.M':ℝ)/2 ≤ legDistance (X₀.shortIn n) o a) →
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (fun V => fullFormalValue Y B Z o 6 V-windowFormalValue Y B Z o L 6 V)
        (6*X₀.eps^6) := by
  obtain ⟨C,hC,hjet⟩ := near_window_jet n
  refine ⟨C,hC,?_⟩
  intro X₀ K J s hK hX hs hJ hJ' hscale q c B₀ N hq hN htail Y o B Z hZ L hL
  have hX' : X₀.IsLarge 9 J := Tools.isLarge_mono hX (by omega) (by linarith) le_rfl
  have he := hX.normal.eps_pos
  have he₁ := (eps_properties X₀ hX.normal.strength).2.1
  let I := X₀.shortIn n
  let f (j : ℕ) (V : Config Lattice n) := X₀.eps^j *
    ((I.term j o).eval (readLegs X₀ Y V (B := B) Z) -
      ((I.term j o).inWindow L).eval (readLegs X₀ Y V (B := B) Z))
  have hrate : J⁻¹ ≤ q/8 := by
    have h := inv_anti₀ (by positivity : 0 < 8*K) hJ
    rw [mul_inv] at h
    linarith
  have habs := spatial_tail_absorb hX (by linarith) (by positivity : 0 ≤ 9*C^12000*K)
    hJ' (a := 108000) (b := 0) (c := q/8) hs (by omega) hrate
  have hterm (j : ℕ) (hj : j < 6) :
      Periods.plane.SmoothLe 8 X₀.u' Y (Periods.plane.bondsIn (Periods.plane.ball X₀.M' Y))
        (f j) (X₀.eps^6) := by
    have H := hjet X₀ K J hK hX' hscale Y o B Z hZ (I.term j o) 3000 N q
      ((X₀.M':ℝ)/2) L htail.q_pos.le (htail.degree o j (by omega))
      (htail.terms o j (by omega)) hL
    apply smoothLe_mono_real (smoothLe_mul_const H (X₀.eps^j))
    rw [abs_of_nonneg (pow_nonneg he.le _)]
    have hdist : -(q/2)*((X₀.M':ℝ)/2) ≤ -(q/8)*X₀.M := by
      nlinarith only [mul_le_mul_of_nonneg_left hX.ratioM.2 htail.q_pos.le]
    calc
      _ ≤ 1*(9*(Real.exp (-(q/8)*X₀.M)*K)*(C*X₀.big^9)^(4*3000)) := by
        have hN₀ := htail.N_nonneg
        have hc₀ : 0 ≤ (C*X₀.big^9)^(4*3000) := by positivity [hX.normal.big]
        gcongr
        exact pow_le_one₀ he.le he₁
      _ = (9*C^12000*K)*X₀.big^108000*X₀.b^0*Real.exp (-(q/8)*X₀.M) := by
        simp only [mul_pow,← pow_mul,Nat.reduceMul,pow_zero,mul_one]
        ring
      _ ≤ _ := habs
  have H := smoothLe_sum_real (Finset.range 6) f (fun _ => X₀.eps^6)
    (fun j hj => hterm j (Finset.mem_range.mp hj))
  have hf : (fun V => fullFormalValue Y B Z o 6 V-windowFormalValue Y B Z o L 6 V) =
      fun V => ∑ j ∈ Finset.range 6, f j V := by
    funext V
    unfold fullFormalValue windowFormalValue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f,I]
    ring
  rw [hf]
  apply smoothLe_mono_real H
  simp

end SigmaModel.WindowRetained.CommonRead
