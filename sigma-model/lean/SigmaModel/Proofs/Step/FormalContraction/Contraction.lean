module

public import SigmaModel.Proofs.Step.FormalContraction.DiagonalOutput
public import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
public import SigmaModel.Proofs.Step.Array.Proof
public import SigmaModel.Proofs.Step.PolynomialSums.PolynomialSums
public import SigmaModel.Proofs.Obs.Covariance.Covariance
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Step.Exact.Exact

/-!
# FormalContraction
Paper L1970–L1984 (including the quarter-turn version L6825–L6843).
The first-order predicted differences give four or six factors of the inverse
side; the quadratic diagonal uses the cancellation of the linear and mixed terms.
-/

public section

namespace SigmaModel

open Classical
open FormalContraction

private theorem block_card_bound (g : StepGrid) (hg : g.IsLawful) :
    (g.block.card : ℝ) ≤ 25 * (g.side : ℝ)^2 := by
  have h := ObsEnergy.block_card_le hg
  rw [Fintype.card_coe] at h
  have he : (ObsEnergy.blockBox g.side).card = (4*g.side+1)^2 := by
    simp [ObsEnergy.blockBox, Pi.card_Icc, Int.card_Icc]
    omega
  rw [he] at h
  have h' : (g.block.card : ℝ) ≤ (4*(g.side : ℝ)+1)^2 := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  refine h'.trans ?_
  have h2 : 4*(g.side : ℝ)+1 ≤ 5*(g.side : ℝ) := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*(g.side : ℝ)+1) h2 2]

private theorem diagonalGain_le (g : StepGrid) (hg : g.IsLawful) {K : ℝ} (_hK : 0 ≤ K)
    {h : ℕ} (hh : h = 1 ∨ h = 2 ∨ h = 3) :
    diagonalGain g K h ≤ (6*K^2 + (3*K)^4 + (3*K)^6) / (g.side : ℝ)^4 := by
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hside : (0 : ℝ) < g.side := by linarith
  rcases hh with rfl|rfl|rfl
  · simp only [diagonalGain, ite_true]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [sq_nonneg ((3*K)^2), sq_nonneg ((3*K)^3)]
  · simp only [diagonalGain, show 2 ≠ 1 by decide, ite_false]
    rw [show 2*2=4 by decide, div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [sq_nonneg K, sq_nonneg ((3*K)^3)]
  · simp only [diagonalGain, show 3 ≠ 1 by decide, ite_false]
    rw [show 2*3=6 by decide, div_pow]
    calc
      _ ≤ (3*K)^6 / (g.side : ℝ)^4 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [sq_nonneg K, sq_nonneg ((3*K)^2)]

private theorem uniform_gain (σ₀ K : ℝ) (hK : 0 ≤ K) :
    ∃ ℓ₀ : ℕ, ∀ g : StepGrid, g.IsLawful → ℓ₀ ≤ g.side →
      ∀ σ : ℝ, σ ≤ σ₀ → ∀ h : ℕ, (h = 1 ∨ h = 2 ∨ h = 3) →
        ∀ t : ℝ, 0 ≤ t →
        (1 + 2*polyWeight σ (1,0)^2) * (g.block.card * (diagonalGain g K h*t)) ≤ t/2 := by
  let D := 1 + 2*polyWeight σ₀ (1,0)^2
  let C := 6*K^2 + (3*K)^4 + (3*K)^6
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨ℓ₀,hℓ₀⟩ := exists_nat_ge (50*D*C+1)
  refine ⟨ℓ₀, fun g hg hℓ σ hσ h hh t ht => ?_⟩
  have h1 : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hside : (0 : ℝ) < g.side := by linarith
  have hσw : polyWeight σ (1,0) ≤ polyWeight σ₀ (1,0) := by
    unfold polyWeight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg _))) (by positivity)
  have hσD : 1+2*polyWeight σ (1,0)^2 ≤ D := by
    dsimp [D]
    have hh := pow_le_pow_left₀ (by unfold polyWeight; positivity) hσw 2
    linarith
  have hgain := diagonalGain_le g hg hK hh
  have hn : 0 ≤ diagonalGain g K h := by unfold diagonalGain; split_ifs <;> positivity
  have hl : 50*D*C+1 ≤ (g.side : ℝ) := hℓ₀.trans (by exact_mod_cast hℓ)
  have hle : D * 25 * C / (g.side : ℝ)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ (g.side : ℝ) from hside.le)]
  calc
    _ ≤ D * (25*(g.side : ℝ)^2 * ((C/(g.side : ℝ)^4)*t)) := by
      exact mul_le_mul hσD (mul_le_mul (block_card_bound g hg)
        (mul_le_mul_of_nonneg_right hgain ht) (mul_nonneg hn ht) (by positivity))
        (by positivity) hD
    _ = (D*25*C/(g.side : ℝ)^2)*t := by field_simp
    _ ≤ (1/2 : ℝ)*t := mul_le_mul_of_nonneg_right hle ht
    _ = _ := by ring

private theorem anchor_affine_abs {g : StepGrid} {ρ K : ℝ} (hρ : 0 < ρ)
    {F : Gram Lattice Lattice}
    (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K) :
    Summable fun r : Fin 1 → Site 0 0 × Site 0 0 =>
      |coefFamily 1 F r * dispInner (r 0).1 (r 0).2| :=
  affine_abs_summable (div_nonneg hρ.le (by norm_num))
    (family_of_anchor_norm hρ (div_nonneg hρ.le (by norm_num)) le_rfl hF)

private theorem formalContraction_of_inputs (hPrediction : Prediction.Stmt)
    (hExact : FormalExact.Stmt) (hBounds : FormalBounds.Stmt) : FormalContraction.Stmt := by
  intro 𝒞
  by_cases hv : 𝒞.IsValid
  swap
  · refine ⟨1,1,by norm_num,?_⟩
    intro g O sym κ C ε ε' hO
    exact False.elim (hv hO.valid)
  obtain ⟨cP,BP,ℓP,hcP,hBP,hPred⟩ := hPrediction 𝒞.A 𝒞.F
  obtain ⟨σ₀,K,hσ₀,hK,hArray⟩ := PredictionArray.proof cP BP hcP hBP
  obtain ⟨ℓ₀,hGain⟩ := uniform_gain σ₀ K hK.le
  refine ⟨σ₀,max ℓP ℓ₀,hσ₀,?_⟩
  intro g O sym κ C ε ε' hO hℓ n σ N a a' hσ ha ha'
  have hg := hO.regular.grid.lawful
  obtain ⟨hPredDiff,hMass,hAffine⟩ := hPred g hO.regular.grid
    ((le_max_left _ _).trans hℓ) κ C hO.regular.form hO.regular.cov
  rw [← hO.regular.step.2.1] at hPredDiff hMass hAffine
  have hPred0 : KernelLe (fun x Y => g.centreDist x Y/g.side) cP
      O.pred BP (BP*(g.side : ℝ)^2) := by
    simpa [latticeDiff] using hPredDiff [] (by simp)
  have hArrHyp : ∀ ds : List (Fin 2), ds.length ≤ 3 →
      ∀ (x : Lattice) (S : Finset Lattice),
        ∑ Y ∈ S, Real.exp (cP * (g.centreDist x Y / g.side)) *
          |latticeDiff ds (fun x => O.pred x Y) x| ≤ BP / (g.side : ℝ)^ds.length := by
    intro ds hds x S
    have h := (hPredDiff ds hds).1 x
    have hh := h.1.sum_le_tsum S (fun _ _ => mul_nonneg (Real.exp_nonneg _) (_root_.norm_nonneg _))
    simpa only [Real.norm_eq_abs] using hh.trans h.2
  have hRows (p : ℕ × ℕ) : PredictionRows g O.pred (σ p) K := by
    apply predictionRows_of_array g O.pred (hσ p).1.le hK.le hg.side_pos
    exact hArray g hg O.pred hArrHyp (latticeWeight (σ p))
      (.inr ⟨σ p,(hσ p).1,(hσ p).2,rfl⟩)
  obtain ⟨c,B,hc,_,hB,hSmall⟩ := class_smallOn Covariance.proof 𝒞 hv
    cP BP hcP hBP g.side hg.side_pos 1 one_pos
  have hOsmall := hSmall g rfl O κ C ε ε' hO.regular hPred0
  let B' := max B N
  have hOs : O.SmallOn g Periods.plane Periods.plane c B' :=
    smallOn_bound_mono hOsmall (le_max_left _ _)
  have hBa : InBox σ (fun _ => B') a := fun p hp =>
    bound_mono (ha p hp) (le_max_right _ _)
  have hBa' : InBox σ (fun _ => B') a' := fun p hp =>
    bound_mono (ha' p hp) (le_max_right _ _)
  let I : FormalInput Lattice Lattice := ⟨n,g,Periods.plane,Periods.plane,O,𝒞.c₀,sym,a⟩
  let J : FormalInput Lattice Lattice := {I with poly := a'}
  have hI : formalInput n 𝒞.c₀ sym g O a Periods.plane Periods.plane = I := by
    simp [formalInput, StepOps.fold_plane, I]
  have hJ : formalInput n 𝒞.c₀ sym g O a' Periods.plane Periods.plane = J := by
    simp [formalInput, StepOps.fold_plane, I, J]
  have hsym := hO.symm.imp id And.left
  have hs : sym.Nonempty := Finset.card_pos.mp (by exact_mod_cast sym_card_pos hsym)
  have hspin := adapted_spin_jet hExact 𝒞 g O sym κ C ε ε' hO n a hMass c B' hc hOs
  rw [hI] at hspin
  have hSumI := FormalPolynomialSums.proof Lattice Lattice I c B' σ hc
    (fun p => (hσ p).1) hg (plane_coarse g) hOs hBa
  have hSumJ := FormalPolynomialSums.proof Lattice Lattice J c B' σ hc
    (fun p => (hσ p).1) hg (plane_coarse g) hOs hBa'
  obtain ⟨ρ,Kb,hρ,hKb,hbound⟩ := hBounds n g.side 𝒞.c₀ c B' σ hc (fun p => (hσ p).1)
  obtain ⟨hMeanI,hOriginI,_⟩ := hbound g sym hg rfl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a hOs hBa
  obtain ⟨hMeanJ,hOriginJ,_⟩ := hbound g sym hg rfl hs Lattice Lattice
    Periods.plane Periods.plane (plane_coarse g) O a' hOs hBa'
  have hOut : DiagonalData I a' σ K N :=
    ⟨rfl,rfl,hsym,hg,(fun p => (hσ p).1),hK.le,hRows,hMass,hAffine,ha,ha',
      hspin.1,hspin.2,hSumI,hSumJ,hMeanI,hMeanJ,
      anchor_affine_abs hρ (hOriginI 0).2.2.1,
      anchor_affine_abs hρ (hOriginI 0).2.2.2.1,
      anchor_affine_abs hρ (hOriginJ 0).2.2.1,
      anchor_affine_abs hρ (hOriginJ 0).2.2.2.1⟩
  dsimp only
  rw [hI,hJ]
  refine ⟨?_,hOut.alpha_eq,hOut.zeta_eq⟩
  intro p hp hEarlier t ht
  rw [hOut.output_family p hp hEarlier]
  have hh : p.2 = 1 ∨ p.2 = 2 ∨ p.2 = 3 := by
    simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp
  exact bound_mono (predictionSlot_family I rfl rfl hsym hg (hσ p).1.le
    (hRows p) hK.le p _ ht)
    (hGain g hg ((le_max_right _ _).trans hℓ) (σ p) (hσ p).2 p.2 hh t (bound_nonneg ht))

theorem FormalContraction.proof_of (hBounds : FormalBounds.Stmt) : FormalContraction.Stmt :=
  formalContraction_of_inputs Prediction.proof FormalExact.proof hBounds

end SigmaModel

