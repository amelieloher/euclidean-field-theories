module

public import SigmaModel.Proofs.Count.TransferSmooth.Counter
public import SigmaModel.Proofs.Count.TransferSmooth.DataNorm
public import SigmaModel.Proofs.Count.TransferSmooth.JetBudget
public import SigmaModel.Statements.Step.Assembly

/-! # Fixed-scale smooth transfer with uniform restoration data (L7005–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

variable {n : ℕ}

/-- Uniform regularity and scalar bounds at one fixed remaining depth. -/
structure SmoothStep (R : Restoration ℂ n) (M : ℕ) (u h Ne Np Lp B₀ : ℝ) : Prop where
  scale : R.M = M ∧ R.u = u
  raw : ∃ N, R.raw.IsRegular Periods.plane 7 M u 32 N
  energy : R.energyRaw.IsRegular Periods.plane 7 M u 33 Ne
  guard : ‖R.strength - (R.b : ℂ)‖ ≤ R.b/4
  shift_bound : ‖R.shift‖ ≤ h
  powers : ∀ p ∈ polyOrders, ‖R.strength ^ ((p.2 : ℤ) - p.1)‖ ≤ B₀
  poly : ∀ B : ℂ, ‖B - (R.b : ℂ)‖ ≤ R.b/4 →
    (R.polyRaw B).IsRegular Periods.plane 7 M u 33 Np
  lipschitz : ∀ B B' : ℂ, ‖B - (R.b : ℂ)‖ ≤ R.b/4 →
    ‖B' - (R.b : ℂ)‖ ≤ R.b/4 →
    (R.polyRaw B - R.polyRaw B').NormLe Periods.plane 7 M u 32 (Lp * ‖B-B'‖)

private noncomputable def counter_regular [Nonempty (Sph n)] {R : Restoration ℂ n}
    {M : ℕ} {u h Ne Np Lp B₀ : ℝ} (hu : 0 < u)
    (hR : SmoothStep R M u h Ne Np Lp B₀) : CounterRegular R 7 32 := by
  refine ⟨Classical.choose hR.raw,Ne,Np,?_,?_,?_⟩
  · rw [hR.scale.1,hR.scale.2]
    exact Classical.choose_spec hR.raw
  · rw [hR.scale.1,hR.scale.2]
    exact hR.energy.mono_exp hu (by norm_num)
  · rw [hR.scale.1,hR.scale.2]
    exact (hR.poly R.strength hR.guard).mono_exp hu (by norm_num)

private theorem shift_difference {R S : Restoration ℂ n} (hb : R.b = S.b) :
    R.shift - S.shift = R.strength - S.strength := by
  simp only [Restoration.strength, hb]
  ring

private theorem shifted_budget {R S : Restoration ℂ n} {M : ℕ} {u Ne h τ t : ℝ}
    (hE : R.energyRaw.IsRegular Periods.plane 7 M u 32 Ne)
    (hF : S.energyRaw.IsRegular Periods.plane 7 M u 32 Ne)
    (hd : (R.energyRaw-S.energyRaw).NormLe Periods.plane 7 M u 32 τ)
    (hb : R.b = S.b) (hshift : ‖R.shift‖ ≤ h)
    (hstrength : ‖R.strength-S.strength‖ ≤ t) (hτ : 0 ≤ τ) (hNe : 0 ≤ Ne) :
    (shiftedEnergy R - shiftedEnergy S).NormLe Periods.plane 7 M u 32 (h*τ+t*Ne) := by
  have hL := ((TermFamily.isRegular_iff _).mp hE).2.1
  have hL' := ((TermFamily.isRegular_iff _).mp hF).2.1
  obtain ⟨hA,hAn⟩ := TermFamily.const_mul_tested (local_sub hL hL') hd R.shift
  obtain ⟨hB,hBn⟩ := TermFamily.const_mul_tested hL' hF.bound (R.shift-S.shift)
  have ha := normLe_add hAn hBn hA.smooth hB.smooth
  have he : shiftedEnergy R - shiftedEnergy S =
      (fun Y P E q => R.shift * (R.energyRaw-S.energyRaw) Y P E q) +
      (fun Y P E q => (R.shift-S.shift) * S.energyRaw Y P E q) := by
    funext Y P E q
    simp only [shiftedEnergy, Pi.add_apply, Pi.sub_apply]
    ring
  rw [he]
  apply ha.mono_budget
  rw [shift_difference hb]
  exact add_le_add (mul_le_mul_of_nonneg_right hshift hτ)
    (mul_le_mul_of_nonneg_right hstrength hNe)

/-- At fixed weights and scales, uniform smallness of the raw, strength and tensor differences
gives small restored smooth norms, on every period with a regular raw input. -/
theorem fixed_norm_transfer (n M : ℕ) (u h Ne Np Lp B₀ ε : ℝ)
    (sym : Finset (Bool × Bool × Bool)) (hid : (false,false,false) ∈ sym)
    (hM : 0 < M) (hu : 0 < u) (hh : 0 ≤ h) (hNe : 0 ≤ Ne) (hLp : 0 ≤ Lp)
    (hB₀ : 0 ≤ B₀) (hε : 0 < ε) [Nonempty (Sph n)] :
    ∃ t : ℝ, 0 < t ∧ ∀ (R S : Restoration ℂ n),
      SmoothStep R M u h Ne Np Lp B₀ → SmoothStep S M u h Ne Np Lp B₀ →
      R.b = S.b → R.sym = sym → S.sym = sym → R.geom.c₀ = S.geom.c₀ →
      (∀ f, R.testValue f = S.testValue f) →
      (∀ μ Y f, R.testSlope μ Y f = S.testSlope μ Y f) →
      (∀ Y l, |rootCoefficient R Y l-rootCoefficient S Y l| ≤ t) →
      (∀ p ∈ polyOrders, ∀ d, |R.poly p.1 p.2 d-S.poly p.1 p.2 d| ≤ t) →
      ‖R.strength-S.strength‖ ≤ t →
      (R.raw-S.raw).NormLe Periods.plane 7 M u 32 t →
      ∀ {G : Type} [AddCommGroup G] (T : Periods G) (F H : TermFamily ℂ n G),
      F.IsLocal T 7 u → H.IsLocal T 7 u →
      (F-H).NormLe T 7 M u 32 t →
      (R.smoothOn T F-S.smoothOn T H).NormLe T 7 M u 32 ε := by
  obtain ⟨C,hC,hcounter⟩ := counter_fold_difference n 7 u hu (by decide)
  let ξ := ε / ((1+Real.exp (2*32))*(3+2*C))
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let τ := ξ / (2*(1+h))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨tE,htE,henergy⟩ := energy_norm_transfer n 7 M u 32 Ne τ sym hid
    hM hu (by norm_num) hτ
  obtain ⟨tP,htP,hpoly⟩ := polynomial_norm_transfer n 7 M u 32 Np τ B₀ sym hid
    hM hu (by norm_num) hτ hB₀
  let t := min (min tE tP) (ξ/(2*(1+Ne+Lp)))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t ≤ tE := (min_le_left _ _).trans (min_le_left _ _)
  have ht₂ : t ≤ tP := (min_le_left _ _).trans (min_le_right _ _)
  have ht₃ : t ≤ ξ/(2*(1+Ne+Lp)) := min_le_right _ _
  have hsmall : t * (2*(1+Ne+Lp)) ≤ ξ := (le_div_iff₀ (by positivity)).mp ht₃
  have hτ' : τ * (2*(1+h)) = ξ := by dsimp [τ]; field_simp
  have htξ : t ≤ ξ := by nlinarith [mul_nonneg ht.le hNe, mul_nonneg ht.le hLp]
  have hEsmall : h*τ+t*Ne ≤ ξ := by
    nlinarith [mul_nonneg ht.le hLp]
  have hPsmall : τ+Lp*t ≤ ξ := by
    nlinarith [mul_nonneg hτ.le hh, mul_nonneg ht.le hNe]
  refine ⟨t,ht,?_⟩
  intro R S hR hS hb hRs hSs hc₀ hval hsl hroot hcoef hs hd G _ T F H hF hH hdiff
  have hexp : (32 : ℝ)+1 = 33 := by norm_num
  have hE := henergy R S hRs hSs hc₀ (by simpa only [hexp] using hR.energy)
    (by simpa only [hexp] using hS.energy) (fun Y l => (hroot Y l).trans ht₁)
  have hEd := shifted_budget (hR.energy.mono_exp hu (by norm_num))
    (hS.energy.mono_exp hu (by norm_num)) hE hb hR.shift_bound hs hτ.le hNe
  have hguard : ‖R.strength - (S.b : ℂ)‖ ≤ S.b/4 := by rw [← hb]; exact hR.guard
  have hP := hpoly R S R.strength hRs hSs hR.powers
    (by simpa only [hexp] using hR.poly _ hR.guard)
    (by simpa only [hexp] using hS.poly _ hguard) (fun p hp d => (hcoef p hp d).trans ht₂)
  have hPL := ((TermFamily.isRegular_iff _).mp (hR.poly _ hR.guard)).2.1
  have hQL := ((TermFamily.isRegular_iff _).mp (hS.poly _ hguard)).2.1
  have hSL := ((TermFamily.isRegular_iff _).mp (hS.poly _ hS.guard)).2.1
  have hPd := normLe_add hP (hS.lipschitz _ _ hguard hS.guard)
    (local_sub hPL hQL).smooth (local_sub hQL hSL).smooth
  have he : (R.polyRaw R.strength-S.polyRaw R.strength) +
      (S.polyRaw R.strength-S.polyRaw S.strength) =
      R.polyRaw R.strength-S.polyRaw S.strength := by abel
  rw [he] at hPd
  have hPdsmall := hPd.mono_budget
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hLp)).trans hPsmall)
  have hM' : R.M = S.M := hR.scale.1.trans hS.scale.1.symm
  obtain ⟨⟨N,hRN⟩,⟨N',hSN⟩,hD⟩ := hcounter T R S 32 (by norm_num)
    hR.scale.2 hS.scale.2 hM' hval hsl (counter_regular hu hR) (counter_regular hu hS)
    ξ ξ ξ (by rw [hR.scale.1]; exact hd.mono_budget htξ)
    (by rw [hR.scale.1]; exact hEd.mono_budget hEsmall)
    (by rw [hR.scale.1]; exact hPdsmall)
  rw [← hR.scale.2] at hRN hSN hD
  have hr := smoothOn_foldBudget (R := R) (S := S) (F := F) (H := H) (A := ξ)
    (r := 7) (by rwa [hR.scale.2])
    (by norm_num : 0 ≤ (32 : ℝ)) hM' (by rwa [hR.scale.2]) (by rwa [hR.scale.2])
    (by rw [hR.scale.1,hR.scale.2]; exact hdiff.mono_budget htξ) hRN hSN hD
  rw [hR.scale.1,hR.scale.2] at hr
  apply hr.mono_budget
  calc
    _ = ((1+Real.exp (2*32))*(3+2*C))*ξ := by ring
    _ = ε := by dsimp [ξ]; field_simp
    _ ≤ ε := le_rfl

end SigmaModel.CountTransfer
