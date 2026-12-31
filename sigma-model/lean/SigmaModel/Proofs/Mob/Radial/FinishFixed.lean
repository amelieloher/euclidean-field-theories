module

public import SigmaModel.Proofs.Mob.Radial.FlowEstimate
public import SigmaModel.Proofs.Mob.Radial.ScaleBudget
public import SigmaModel.Proofs.Mob.Radial.TensorReduction

/-! Closing the fixed-history estimate after the centered flow, L5253–L5261. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped SpinMeanLinear CostAngleChord
open scoped ENNReal NNReal

/-- Finish the history telescope with the uniformly budgeted local steps. -/
theorem finish_fixed_history {n L i j h k : ℕ} [NeZero L] {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (_hi : i ≤ j) (hj : j+h ≤ k)
    (hcomp : X.IsCompatible g k) (hreg : ∀ r < k, (g r).IsRegular Ag ∧ 0 < b r)
    (p : ℝ≥0) (hp : 1 ≤ p) (a : Lattice) (x M : ℝ) (hx : 2 ≤ x) (_hM : 2 < M)
    {A J N : ℝ} (flow : RadialFlow (n := n) (fun m => b (j+m)) h A J N)
    (Cs : ℝ) (hCs : 0 ≤ Cs) (hCs' : Cs ≤ x) (hA : 0 ≤ A) (hA' : A ≤ x)
    (Ucut Bcut : ℕ → ℝ) (cut : ∀ m, m ≤ h →
      FlowCutoff (b (j+m)) (flow.R m).val (Ucut m) (Bcut m))
    (hUcut : ∀ m ≤ h, 0 ≤ Ucut m ∧ Ucut m ≤ x^6/(2:ℝ)^m)
    (ha : ∀ m ≤ h, |flow.a m| ≤ x^5)
    (hdepth : (h:ℝ)+1 ≤ x) (hpow : x^(M+30) ≤ (2:ℝ)^h)
    (hbj : 1 < b j)
    (Ψ : Amb n → Amb n) (_hΨ : Measurable Ψ) (Z : ℝ)
    (W : (spinWindow 0 (spinRadius 1 (b j)) → Amb n) → Amb n) (hW : SpinCOne W)
    (hWb : ∀ q : Config (spinWindow 0 (spinRadius 1 (b j))) n, ‖W (ambientConfig q)‖ ≤ Cs)
    (hflowR : (flow.R 0).val = degreeOneIso n ∘ W -
      flow.a 0 • (flow.V 0 (Nat.zero_le _)).val)
    (htail : ∀ z : Lattice, (X.locMarginal (n := n) g b β j)
      {q | ¬ spinGood (b j) 1 (fun y : spinWindow 0 (spinRadius 1 (b j)) =>
        q ((X.per j).proj (z+y.1)))} ≤ ENNReal.ofReal ((x^(-M-29))^(p:ℝ)))
    (vcoef : ℕ → ℝ)
    (hred : SpinLpLe (X.locHistoryLaw g b β k) p
      ((fun q : X.LocHistory k n => degreeOneIso n (spinCellMean (L^(k-i)) a none (fun z =>
        Ψ (spinMeanVector 0 (L^i) Z X z none (q ⟨0,by omega⟩))))) -
        historyCell X ⟨j,by omega⟩ (L^(k-j)) a (spinRadius 1 (b j))
          (degreeOneIso n ∘ W)) (x^(-M-3)))
    (hstepbound : ∀ m (hm : m < h), SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCut X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (b (j+m)) (flow.R m).val -
        flow.a (m+1) • historyCell X ⟨j+(m+1),by omega⟩ (L^(k-(j+(m+1)))) a
          (spinRadius 1 (b (j+(m+1)))) (flow.V (m+1) (by omega)).val -
        historyCut X ⟨j+(m+1),by omega⟩ (L^(k-(j+(m+1)))) a (b (j+(m+1))) (flow.R (m+1)).val)
      (x^(-M-3)))
    (href : ∀ m (hm : m ≤ h), SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCell X ⟨j+m,by omega⟩ (L^(k-(j+m))) a (spinRadius 1 (b (j+m)))
        (flow.V m hm).val-vcoef m • (fun q : X.LocHistory k n => degreeOneIso n
          (spinMeanVector 0 (L^k) Z X a none (q ⟨0,by omega⟩)))) (x^(-M-9))) :
    let U := fun q : X.LocHistory k n => spinCellMean (L^(k-i)) a none (fun z =>
      Ψ (spinMeanVector 0 (L^i) Z X z none (q ⟨0,by omega⟩)))
    let E := fun q : X.LocHistory k n =>
      spinMeanVector 0 (L^k) Z X a none (q ⟨0,by omega⟩)
    let α := ∑ m ∈ Finset.range (h+1), flow.a m*vcoef m
    SpinLpLe (X.locHistoryLaw g b β k) p (U-α • E) (5*x^(-M)) := by
  intro U E α
  let μ := X.locHistoryLaw (n := n) g b β k
  let U₁ := fun q => degreeOneIso n (U q)
  let E₁ := fun q => degreeOneIso n (E q)
  let W₁ := historyCell X (⟨j,by omega⟩ : Fin (k+1)) (L^(k-j)) a
    (spinRadius 1 (b j)) (degreeOneIso n ∘ W)
  have hxpos : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hT₀ : 0 ≤ x^(-M-29) := by positivity
  have hxM : x^(-M-3) ≤ x^(-M) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only)
  have hrpow (u : ℝ) (e : ℕ) : x^e*x^u = x^((e:ℝ)+u) := by
    rw [Real.rpow_add hxpos,Real.rpow_natCast]
  have hUcut' m (hm : m ≤ h) : Ucut m ≤ x^6 :=
    (hUcut m hm).2.trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hstart : SpinLpLe μ p
      (W₁-flow.a 0 • historyCell X ⟨j,by omega⟩ (L^(k-j)) a (spinRadius 1 (b j))
        (flow.V 0 (Nat.zero_le _)).val -
        historyCut X ⟨j,by omega⟩ (L^(k-j)) a (b j) (flow.R 0).val) (x^(-M-3)) := by
    have hh := history_initial hn hcomp hreg (⟨j,by omega⟩ : Fin (k+1))
      hbj (L^(k-j)) (pow_pos (NeZero.pos L) _) a p hp
      (degreeOneIso n ∘ W) (flow.V 0 (Nat.zero_le _)).val
      (flow.R 0).val (flow.a 0) hflowR (cOne_comp_iso W hW)
      (flow.V 0 (Nat.zero_le _)).smooth (cut 0 (Nat.zero_le _)).smooth₀
      Cs A (Ucut 0) (x^(-M-29)) hCs hA (hUcut 0 (Nat.zero_le _)).1 hT₀
      (fun q => by rw [Function.comp_apply,LinearIsometryEquiv.norm_map]; exact hWb q)
      (flow.V 0 (Nat.zero_le _)).bound (cut 0 (Nat.zero_le _)).value₀ htail
    refine hh.mono ?_
    have hh' := mul_le_mul (ha 0 (Nat.zero_le _)) hA' hA (show 0 ≤ x^5 by positivity)
    have hs : Cs+|flow.a 0| * A+Ucut 0 ≤ 3*x^6 := by
      have hx6 : x ≤ x^6 := by simpa using pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 6)
      nlinarith only [hh',hCs',hUcut' 0 (Nat.zero_le _),hx6]
    calc
      _ ≤ 3*x^6*x^(-M-29) := mul_le_mul_of_nonneg_right hs hT₀
      _ = 3*x^(-M-23) := by
        rw [mul_assoc,hrpow (-M-29) 6]
        congr 2
        norm_num
        ring
      _ ≤ x^3*x^(-M-23) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by norm_num : (3:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hx _)
      _ ≤ _ := by
        rw [hrpow]; norm_num
        exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only)
  have hend : SpinLpLe μ p
      (historyCut X ⟨j+h,by omega⟩ (L^(k-(j+h))) a (b (j+h)) (flow.R h).val)
      (x^(-M-3)) := by
    have hh := historyCell_bound (β := β) hn hcomp hreg (⟨j+h,by omega⟩ : Fin (k+1))
      (L^(k-(j+h))) (pow_pos (NeZero.pos L) _) a (spinRadius 1 (b (j+h))) p hp
      _ (cut h le_rfl).smooth₀ (Ucut h) (hUcut h le_rfl).1 (cut h le_rfl).value₀
    refine hh.mono ((hUcut h le_rfl).2.trans ?_)
    calc
      _ ≤ x^6/x^(M+30) := div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hxpos _) hpow
      _ = x^(6-(M+30)) := by rw [← Real.rpow_natCast,← Real.rpow_sub hxpos]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only)
  have hfinal := flow_telescope (L := L) (X := X) (g := g) (b := b) (β := β)
    (j := j) (h := h) hj p hp a flow U₁ E₁ W₁
    vcoef (fun _ => x^(-M-3)) (fun _ => x^(-M-9)) (x^(-M-3)) (x^(-M-3)) (x^(-M-3))
    (by positivity) (by positivity) (by positivity) (fun _ _ => by positivity)
    (fun _ _ => by positivity) hred hstart hstepbound hend href
  have hfinal' := hfinal.mono (show _ ≤ 5*x^(-M) by
    have hsum := sum_budget hx hdepth flow.a ha (fun _ => x^(-M-3)) (fun _ => x^(-M-9))
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    have hpow' := Real.rpow_le_rpow_of_exponent_le hx₁ (show -M-2 ≤ -M by linarith only)
    linarith only [hsum,hpow',hxM])
  have hh := moment_isometry (degreeOneIso n).symm hfinal'
  convert hh using 1
  funext q
  simp only [U₁,E₁,Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

end SigmaModel.MobRadialBounds
