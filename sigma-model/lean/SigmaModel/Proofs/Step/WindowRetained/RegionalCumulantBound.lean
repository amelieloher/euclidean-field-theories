module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalNearBound
public import SigmaModel.Proofs.Step.WindowRetained.RealCumulantAssembly
public import SigmaModel.Proofs.Step.WindowRetained.RegionalVolume

/-! The summed inner and outer errors with a uniform polynomial budget,
LowWindowRetainedBound, L2012–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory CommonRead LowExpansionAux

local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

theorem near_pair_constant_scale (A D : ℝ) (hA : 0 ≤ A) (hD : 1 ≤ D) :
    nearPairConstant (A*D) ≤ nearPairConstant A*D^2 := by
  have hD₂ : 1 ≤ D^2 := one_le_pow₀ hD
  have hAD : A*D+1 ≤ (A+1)*D := by linarith
  have he : 9*(A*D+1) ≤ (9*(A+1))*D := by linarith
  have h₁ : (9*(A*D+1))^2 ≤ (9*(A+1))^2*D^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity [zero_le_one.trans hD]) he _
  have h₂ : (A*D)^2 = A^2*D^2 := mul_pow _ _ _
  unfold nearPairConstant
  rw [h₂]
  calc
    _ ≤ 9*(2*c*(A^2*D^2)+D^2)+2*c*((9*(A+1))^2*D^2)+
          52*(9*(c*(A^2*D^2)+D^2)+c*((9*(A+1))^2*D^2)) := by
        gcongr
    _ = _ := by ring

@[expose] def retainedBudget (A K : ℝ) :=
  18*(A+1)+1125*(20*K+1)^2*(nearPairConstant A+37)+9

theorem retained_budget_one (A K : ℝ) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    1 ≤ retainedBudget A K := by
  have hP : 0 ≤ nearPairConstant A := by unfold nearPairConstant; positivity
  unfold retainedBudget
  linarith [show 0 ≤ 1125*(20*K+1)^2*(nearPairConstant A+37) by positivity]

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion X Y
local notation "E" => Periods.plane.bondsIn P
local notation "μ" => StepOn.noise X n B ∅

theorem regional_cumulant_bound (hP : FormalWindowPolynomial.Stmt)
    (hW : RegionalWickData n X₀) (hn : 0 < n) (K A J₀ : ℝ) (s : ℕ)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hJ : 1 ≤ J₀) (hX : X₀.IsLarge s J₀)
    (hb : RetainedBasic n X₀ K)
    (H : WindowSetup (n := n) X₀ Y L)
    (hnr : RegionalNearBound (n := n) X₀ Y L (A*X₀.big^162000450))
    (hf : ∀ o, (X₀.M':ℝ)/2 < Periods.plane.dist Y o →
      Periods.plane.SmoothLe 8 X₀.u' Y E
        (fun V => integralCovariance μ (originFirst X B P Y L Y 0 V)
          (originFirst X B P Y L o 0 V)) (X₀.eps^6))
    (hg : ∀ o, (X₀.M':ℝ)/2 < Periods.plane.dist Y o →
      Periods.plane.SmoothLe 8 X₀.u' Y E (formalCovSum (n := n) X₀ Y B W o) (36*X₀.eps^6)) :
    LowWindowRetained X 8 Y W (retainedBudget A K*X₀.eps^6*X₀.big^324000902/2) := by
  let _ : DecidableEq Lattice := Classical.decEq Lattice
  let S := (P).filter (fun o => Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2)
  let R := A*X₀.big^162000450
  let D := X₀.big^162000450
  let N := 1125*(20*K+1)^2*X₀.big^2
  have hS : S ⊆ P := filter_subset _ _
  have hPW := gather_subset_window X₀ Y
  have hSW := hS.trans hPW
  have hfar (o : Lattice) (ho : o ∈ W \ S) :
      (X₀.M':ℝ)/2 < Periods.plane.dist Y o := by
    apply lt_of_not_ge
    intro hh
    have hP' : o ∈ P := (WindowTail.ball_iff Y o X₀.M').mpr (hh.trans (by
      linarith [Nat.cast_nonneg (α := ℝ) X₀.M']))
    exact (mem_sdiff.mp ho).2 (mem_filter.mpr ⟨hP',hh⟩)
  have hp := near_far_sum S P W hS hSW
    (fun o V => integralCovariance μ (originFirst X B P Y L Y 0 V)
      (originFirst X B P Y L o 0 V))
    (formalCovSum X₀ Y B W) (nearPairConstant R*X₀.eps^6) (X₀.eps^6)
    (36*X₀.eps^6)
    (fun o ho => hnr.pair o (mem_filter.mp ho).2)
    (fun o ho => hf o (hfar o (mem_sdiff.mpr ⟨hPW (mem_sdiff.mp ho).1,(mem_sdiff.mp ho).2⟩)))
    (fun o ho => hg o (hfar o ho))
  have hcard : ((W).card:ℝ) ≤ N :=
    (by exact_mod_cast card_le_card (moment_window_subset_padding X Y) :
      ((W).card:ℝ) ≤ (B).card).trans (regional_volume X₀ hK hJ hX hb Y).blocks
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hC : 0 ≤ nearPairConstant R := by unfold nearPairConstant; positivity
  have he := hX.normal.eps_pos
  have hD : 1 ≤ D := one_le_pow₀ hX.normal.big
  have hD₂ : 1 ≤ D^2 := one_le_pow₀ hD
  have hCA : 0 ≤ nearPairConstant A := by unfold nearPairConstant; positivity
  have hpair := smoothLe_mono_real hp (show
      (S.card:ℝ)*(nearPairConstant R*X₀.eps^6)+((P\S).card:ℝ)*X₀.eps^6+
        ((W\S).card:ℝ)*(36*X₀.eps^6) ≤ N*(nearPairConstant A+37)*D^2*X₀.eps^6 by
    have h₁ : (S.card:ℝ) ≤ N :=
      (show (S.card:ℝ) ≤ (W).card by exact_mod_cast card_le_card hSW).trans hcard
    have h₂ : ((P\S).card:ℝ) ≤ N :=
      (show ((P\S).card:ℝ) ≤ (W).card by
        exact_mod_cast card_le_card (sdiff_subset.trans hPW : P\S ⊆ W)).trans hcard
    have h₃ : ((W\S).card:ℝ) ≤ N :=
      (show ((W\S).card:ℝ) ≤ (W).card by
        exact_mod_cast card_le_card (sdiff_subset : W\S ⊆ W)).trans hcard
    calc
      _ ≤ N*(nearPairConstant A*D^2*X₀.eps^6)+N*X₀.eps^6+N*(36*X₀.eps^6) := by
        gcongr
        exact near_pair_constant_scale A D (zero_le_one.trans hA) hD
      _ ≤ N*(nearPairConstant A*D^2*X₀.eps^6)+N*(D^2*X₀.eps^6)+
          N*(36*(D^2*X₀.eps^6)) := by
        gcongr <;> exact le_mul_of_one_le_left (pow_nonneg he.le _) hD₂
      _ = _ := by ring)
  have HH := real_cumulant_assembly X₀ Y L hP hW hn
    (hX.ratioU.1.trans_le hX.ratioU.2.1) H _ _ _ hnr.single hpair hnr.repeated
  unfold LowWindowRetained at HH ⊢
  apply smoothLe_mono_real HH
  have hbig₂ : 1 ≤ X₀.big^2 := one_le_pow₀ hX.normal.big
  have hAD : R+1 ≤ (A+1)*D := by dsimp only [R,D]; linarith
  have hDle : D ≤ X₀.big^324000902 := by
    dsimp only [D]
    exact pow_le_pow_right₀ hX.normal.big (by decide)
  have hbig' : 1 ≤ X₀.big^324000902 := one_le_pow₀ hX.normal.big
  calc
    _ ≤ 9*((A+1)*X₀.big^324000902)*X₀.eps^6+
        N*(nearPairConstant A+37)*D^2*X₀.eps^6/2+
        9*X₀.big^324000902*X₀.eps^6/2 := by
      gcongr
      · exact hAD.trans (mul_le_mul_of_nonneg_left hDle (by positivity))
      · exact le_mul_of_one_le_right (by norm_num) hbig'
    _ = _ := by
      dsimp only [N,D,retainedBudget]
      simp only [← pow_mul]
      ring

end SigmaModel.WindowRetained
