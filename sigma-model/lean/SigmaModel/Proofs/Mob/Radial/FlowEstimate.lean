module

public import SigmaModel.Proofs.Mob.Radial.Continuation
public import SigmaModel.Proofs.Mob.Radial.Endpoints
public import SigmaModel.Proofs.Mob.Radial.ReferenceHistory
public import SigmaModel.Proofs.Mob.Radial.Telescope

/-!
# The averaged continuation estimate
L5253–L5261. All the tests are fixed on the finite lifted interval;
only the final cell, the period, and its history law enter the estimates.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped CostAngleChord
open scoped ENNReal NNReal

/-- Cutoff data for a translated remainder, with its uniform value and derivative bounds. -/
structure FlowCutoff {n : ℕ} (b : ℝ)
    (R : (spinWindow 0 (spinRadius 1 b) → Amb n) → Tensor n 1) (U B : ℝ) where
  F : ∀ o : Lattice, (spinWindow o (spinRadius 1 b) → Amb n) → Tensor n 1
  smooth : ∀ o, SpinCOne (F o)
  value : ∀ o q, ‖F o (ambientConfig q)‖ ≤ U
  deriv : ∀ o q y, spinSiteDeriv (F o) q y ≤ ENNReal.ofReal B
  translate : ∀ o (q : Config Lattice n), F o (fun y => q y.1) = cutoffRead b R q o
  smooth₀ : SpinCOne (fun q => spinChordCutoff (descendingCutoff 1 2) b q • R q)
  value₀ : ∀ q : Config (spinWindow 0 (spinRadius 1 b)) n,
    ‖spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) • R (ambientConfig q)‖ ≤ U

/-- Gather the witnesses of the translated cutoff estimate. -/
theorem make_cutoff {n : ℕ} (hn : 3 ≤ n) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ C b₀ : ℝ, ∃ K : ℕ, 0 < C ∧ 1 < b₀ ∧
      ∀ b ≥ b₀, ∀ N ≥ (0:ℝ), ∀ R : CenteredTest (n := n) (l := 1) (origin b) b J N,
      Nonempty (FlowCutoff b R.val (C*(1+Real.log b)^K*N)
        (C*(1+Real.log b)^K*N/spinNoise b)) := by
  classical
  obtain ⟨C,b₀,K,hC,hb₀,H⟩ := translated_cutoff n hn J hJ
  obtain ⟨C',b₀',K',hC',hb₀',H'⟩ := cutoff_centered n hn J hJ
  refine ⟨max C C',max b₀ b₀',max K K',hC.trans_le (le_max_left _ _),
    hb₀.trans_le (le_max_left _ _),?_⟩
  intro b hb N hN R
  have hb₁ := (le_max_left _ _).trans hb
  have hb₂ := (le_max_right _ _).trans hb
  have hlog : 1 ≤ 1+Real.log b := by linarith [Real.log_nonneg (by linarith : 1 ≤ b)]
  have hnoise : 0 < spinNoise b := noise_pos (by linarith)
  choose F hsmooth hbounds htranslate using H b hb₁ N hN R
  obtain ⟨hs,hb'⟩ := H' b hb₂ 0 (origin b) rfl N hN R
  have hU : C*(1+Real.log b)^K*N ≤ max C C'*(1+Real.log b)^max K K'*N := by
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  have hU' : C'*(1+Real.log b)^K'*N ≤ max C C'*(1+Real.log b)^max K K'*N := by
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _
  exact ⟨⟨F,hsmooth,fun o q => (hbounds o q).1.trans hU,
    fun o q y => (hbounds o q).2 y |>.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hU hnoise.le)),htranslate,hs,
    fun q => (hb' q).1.trans hU'⟩⟩

/-- Apply the averaged step to every level of the fixed centered flow. -/
theorem flow_step_bounds (n : ℕ) (hn : 3 ≤ n) (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {L k j h : ℕ} [NeZero L] {X : TorusChain} {φ : ℝ → ℝ}
      {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ},
      ∀ (hj : j+h ≤ k), X.IsCompatible g k →
      (∀ m < k, (g m).IsRegular Ag ∧ 0 < b m) →
      g = (fun _ => ordinaryGrid φ L) →
      ∀ {A J N : ℝ} (F : RadialFlow (n := n) (fun m => b (j+m)) h A J N),
      ∀ (D : ∀ m, SpinAuxiliary L (spinRadius 1 (b (j+m))) n)
        (U B : ℕ → ℝ) (Cd c' M T : ℝ),
      0 ≤ A → 0 ≤ Cd → 0 ≤ c' → 0 ≤ T →
      (∀ m ≤ h, 0 ≤ U m ∧ 0 ≤ B m ∧ 1 < b (j+m)) →
      (∀ m, m ≤ h → FlowCutoff (b (j+m)) (F.R m).val (U m) (B m)) →
      (∀ m < h, 0 ≤ spinNoise (D m).b ∧ 0 < (D m).σ ∧
        spinNoise (D m).b*(2*(D m).σ^20) < 1) →
      (∀ m < h, ∀ o : Lattice,
        ScalarTransferAtFull X g b β (i := j+m)
          (spinWindow o (spinRadius 1 (b (j+m))))
          (spinWindow ((g (j+m)).index o) (spinRadius 1 (b (j+m+1))))
          o (D m) p Cd c' M) →
      (∀ m < h, ∀ y : (spinAux L (spinRadius 1 (b (j+m)))).Grp 1,
        ((spinAux L (spinRadius 1 (b (j+m)))).per 1).lift y ∈
          spinWindow 0 (spinRadius 1 (b (j+m+1)))) →
      (∀ m (hm : m < h), ∀ q : Config (spinWindow 0 (spinRadius 1 (b (j+(m+1))))) n,
        spinGood (b (j+(m+1))) 3 q →
        spinCellMean L 0 none (fun x => childPrediction (D m) (ordinaryGrid φ L)
          (F.R m).val x q) =
        F.a (m+1) • (F.V (m+1) (by omega)).val (ambientConfig q) +
          (F.R (m+1)).val (ambientConfig q)) →
      (∀ m ≤ h, ∀ z : Lattice, (X.locMarginal (n := n) g b β (j+m))
        {q | ¬ spinGood (b (j+m)) 1
          (fun y : spinWindow 0 (spinRadius 1 (b (j+m))) =>
            q ((X.per (j+m)).proj (z+y.1)))} ≤ ENNReal.ofReal (T^(p:ℝ))) →
      ∀ (a : Lattice) (m : ℕ) (hm : m < h),
        let I : Fin (k+1) := ⟨j+m,by omega⟩
        let I' : Fin (k+1) := ⟨j+(m+1),by omega⟩
        let Nw := ((2*spinRadius 1 (b (j+m))+1)^2 : ℕ)
        let Pw := ((2*(6*spinRadius 1 (b (j+m)))+1)^2 : ℕ)
        SpinLpLe (X.locHistoryLaw g b β k) p
          (historyCut X I (L^(k-(j+m))) a (b (j+m)) (F.R m).val -
            F.a (m+1) • historyCell X I' (L^(k-(j+(m+1)))) a
              (spinRadius 1 (b (j+(m+1)))) (F.V (m+1) (by omega)).val -
            historyCut X I' (L^(k-(j+(m+1)))) a (b (j+(m+1))) (F.R (m+1)).val)
          (C*(Real.sqrt (Cd*Nw*B m*(Nw*B m))*Pw/(L:ℝ)^(k-(j+m)) +
             Cd*(b (j+m))^(-M)*(U m+B m)) +
             (U m+|F.a (m+1)| * A+U (m+1))*T) := by
  obtain ⟨C,hC,H⟩ := history_step n hn p hp
  refine ⟨C,hC,?_⟩
  intro L k j h _ X φ g b β Ag hj hcomp hreg hg A J N F D U B Cd c' M T
    hA hCd hc' hT hbound hcut hsmall htrans hroom hstep htail a m hm I I' Nw Pw
  have hm' : m+1 ≤ h := by omega
  have hik : j+m < k := by omega
  have hcut₀ := hcut m hm.le
  have hcut₁ := hcut (m+1) hm'
  have hnext (q : Config (spinWindow 0 (spinRadius 1 (b (j+(m+1))))) n)
      (hq : spinGood (b (j+(m+1))) 3 q) :
      spinCellMean L 0 none
        (fun x => childPrediction (D m) (g (j+m)) (F.R m).val x q) =
        F.a (m+1) • (F.V (m+1) hm').val (ambientConfig q) +
          (F.R (m+1)).val (ambientConfig q) := by
    rw [hg]
    exact hstep m hm q hq
  have hh := H (X := X) (g := g) (b := b) (β := β) (i := j+m) hik hcomp hreg hg
    (D m) (F.R m).val
  -- The only index rearrangement is the natural successor of the current level.
  have he : j+m+1 = j+(m+1) := by omega
  simp only [Nat.add_assoc] at hh
  exact hh (F.V (m+1) hm').val (F.R (m+1)).val
    (F.a (m+1)) Cd c' M (U m) (B m) A (U (m+1)) T hCd hc'
    (hbound m hm.le).1 (hbound m hm.le).2.1 hA (hbound (m+1) hm').1 hT
    (hbound m hm.le).2.2.le (hbound (m+1) hm').2.2
    (hsmall m hm).1 (hsmall m hm).2.1 (hsmall m hm).2.2
    hcut₀.F hcut₀.smooth hcut₀.value hcut₀.deriv hcut₀.translate
    (by simpa only [Nat.add_assoc] using htrans m hm)
    (by simpa only [Nat.add_assoc] using hroom m hm)
    (F.V (m+1) hm').smooth hcut₁.smooth₀
    (F.V (m+1) hm').bound hcut₁.value₀ hnext (htail (m+1) hm') a

/-- Restore every reference along a fixed continuation and sum the step errors.
The coefficient is a deterministic finite sum of the alignments. -/
theorem flow_telescope {n L j h k : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    (hj : j+h ≤ k) (p : ℝ≥0) (hp : 1 ≤ p) (a : Lattice)
    {A J N : ℝ} (F : RadialFlow (n := n) (fun m => b (j+m)) h A J N)
    (U Xmean W : X.LocHistory k n → Tensor n 1)
    (v e t : ℕ → ℝ) (δ₀ δend δstart : ℝ)
    (hδ₀ : 0 ≤ δ₀) (hδend : 0 ≤ δend) (hδstart : 0 ≤ δstart)
    (he : ∀ m < h, 0 ≤ e m) (ht : ∀ m ≤ h, 0 ≤ t m)
    (hred : SpinLpLe (X.locHistoryLaw g b β k) p (U-W) δ₀)
    (hstart : SpinLpLe (X.locHistoryLaw g b β k) p
      (W-F.a 0 • historyCell X ⟨j,by omega⟩ (L^(k-j)) a
        (spinRadius 1 (b j)) (F.V 0 (Nat.zero_le _)).val -
        historyCut X ⟨j,by omega⟩ (L^(k-j)) a (b j) (F.R 0).val) δstart)
    (hstep : ∀ m (hm : m < h), SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCut X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (b (j+m)) (F.R m).val -
        F.a (m+1) • historyCell X ⟨j+(m+1),by omega⟩ (L^(k-(j+(m+1)))) a
          (spinRadius 1 (b (j+(m+1)))) (F.V (m+1) (by omega)).val -
        historyCut X ⟨j+(m+1),by omega⟩ (L^(k-(j+(m+1)))) a (b (j+(m+1))) (F.R (m+1)).val)
      (e m))
    (hend : SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCut X ⟨j+h,by omega⟩ (L^(k-(j+h))) a (b (j+h)) (F.R h).val) δend)
    (href : ∀ m (hm : m ≤ h), SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCell X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (spinRadius 1 (b (j+m)))
        (F.V m hm).val - v m • Xmean) (t m)) :
    SpinLpLe (X.locHistoryLaw g b β k) p (U-(∑ m ∈ Finset.range (h+1), F.a m*v m) • Xmean)
      (δ₀+δstart+∑ m ∈ Finset.range h,e m+δend+∑ m ∈ Finset.range (h+1),|F.a m| * t m) := by
  classical
  let R : ℕ → X.LocHistory k n → Tensor n 1 := fun m => if hm : m ≤ h then
    historyCut X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (b (j+m)) (F.R m).val else 0
  let V : ℕ → X.LocHistory k n → Tensor n 1 := fun m => if hm : m ≤ h then
    historyCell X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (spinRadius 1 (b (j+m)))
      (F.V m hm).val else 0
  refine radial_telescope _ p hp h U Xmean W R V F.a v e t δ₀ δend δstart
    hδ₀ hδend hδstart he ht hred ?_ ?_ ?_ ?_
  · simpa only [R,V,dite_eq_left (Nat.zero_le h),Nat.add_zero] using hstart
  · intro m hm
    simpa only [R,V,dite_eq_left hm.le,dite_eq_left (by omega : m+1 ≤ h)] using hstep m hm
  · simpa only [R,dite_eq_left le_rfl] using hend
  · intro m hm
    simpa only [V,dite_eq_left hm] using href m hm

/-- If each step is sufficiently accurate, the logarithmic number of errors is harmless. -/
theorem sum_budget {x M : ℝ} {h : ℕ} (hx : 2 ≤ x) (hh : (h:ℝ)+1 ≤ x)
    (a : ℕ → ℝ) (ha : ∀ m ≤ h, |a m| ≤ x^5)
    (e t : ℕ → ℝ) (he : ∀ m < h, e m ≤ x^(-M-3))
    (ht : ∀ m ≤ h, t m ≤ x^(-M-9)) :
    (∑ m ∈ Finset.range h,e m) + (∑ m ∈ Finset.range (h+1), |a m| * t m)
      ≤ 2*x^(-M-2) := by
  have hx' : 0 < x := by linarith
  have hs : (∑ m ∈ Finset.range h,e m) ≤ x^(-M-2) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range h,x^(-M-3) :=
        Finset.sum_le_sum fun m hm => he m (Finset.mem_range.mp hm)
      _ = (h:ℝ)*x^(-M-3) := by simp
      _ ≤ x*x^(-M-3) := by gcongr; linarith
      _ = _ := by
        rw [show x*x^(-M-3) = x^((1:ℝ)+(-M-3)) by
          rw [Real.rpow_add hx',Real.rpow_one]]
        congr 1
        ring
  have ht' : (∑ m ∈ Finset.range (h+1), |a m| * t m) ≤ x^(-M-2) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range (h+1),x^5*x^(-M-9) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm' : m ≤ h := by have := Finset.mem_range.mp hm; omega
        calc
          _ ≤ |a m| * x^(-M-9) := mul_le_mul_of_nonneg_left (ht m hm') (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (ha m hm') (by positivity)
      _ = ((h:ℝ)+1)*(x^5*x^(-M-9)) := by simp
      _ ≤ x*(x^5*x^(-M-9)) := by gcongr
      _ = x^(-M-3) := by
        rw [← mul_assoc,show x*x^5=x^6 by ring,← Real.rpow_natCast,← Real.rpow_add hx']
        norm_num
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  linarith

end SigmaModel.MobRadialBounds

