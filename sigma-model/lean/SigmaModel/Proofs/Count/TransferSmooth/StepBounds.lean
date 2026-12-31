module

public import SigmaModel.Proofs.Count.TransferSmooth.Fixed
public import SigmaModel.Proofs.Count.TransferSmooth.DataFrame

/-! # Uniform scalar and norm bounds at one remaining depth (L7017–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

private theorem strength_powers {b H : ℝ} {B : ℂ} (hH : 1 < H)
    (hb : H/2 ≤ b ∧ b ≤ 2*H) (hB : ‖B-(b : ℂ)‖ ≤ b/4) :
    ∀ p ∈ polyOrders, ‖B ^ ((p.2 : ℤ)-p.1)‖ ≤ 3*H+4+1 := by
  have hb₀ : 0 ≤ b := by linarith [hb.1]
  have hnormb : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb₀]
  have hlo : b ≤ ‖B‖ + ‖B-(b : ℂ)‖ := by
    have he : (b : ℂ) = B - (B-(b : ℂ)) := by ring
    calc
      b = ‖(b : ℂ)‖ := hnormb.symm
      _ = ‖B-(B-(b : ℂ))‖ := congrArg (fun z : ℂ => ‖z‖) he
      _ ≤ _ := norm_sub_le _ _
  have hhi : ‖B‖ ≤ ‖B-(b : ℂ)‖ + b := by
    calc
      ‖B‖ = ‖(B-(b : ℂ))+(b : ℂ)‖ := by congr 1; ring
      _ ≤ ‖B-(b : ℂ)‖ + ‖(b : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [hnormb]
  have hBpos : 0 < ‖B‖ := by linarith [hb.1]
  have hinv : ‖B‖⁻¹ ≤ 4 := by
    rw [inv_eq_one_div, div_le_iff₀ hBpos]
    linarith [hb.1]
  have hup : ‖B‖ ≤ 3*H := by linarith [hb.2]
  intro p hp
  simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [zpow_neg_one] <;> linarith

private theorem eps_le_two (X : StepData) {H : ℝ} (hH : 1 < H) (hb : H/2 ≤ X.b) :
    0 ≤ X.eps ∧ X.eps ≤ 2 := by
  have hp : 0 < X.b := by linarith
  have hs := Real.sq_sqrt hp.le
  have hs' : 0 < √X.b := Real.sqrt_pos.2 hp
  have hhalf : 1/2 ≤ √X.b := by nlinarith
  refine ⟨inv_nonneg.mpr hs'.le,?_⟩
  unfold StepData.eps
  rw [inv_eq_one_div,div_le_iff₀ hs']
  linarith

/-- Construct the fixed-depth comparison data from the regular-step bounds. -/
theorem make_smoothStep {n : ℕ} {e v : Amb n} (f : IsFrame e v)
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepData) (D : BulkPart ℂ n) (Y : StepOn ℂ n G G')
    (M : ℕ) (u H big Ce K : ℝ) (m : ℕ)
    (hu : 0 < u) (hM : 0 < M) (hH : 1 < H) (hK : 0 ≤ K)
    (hb : H/2 ≤ X.b ∧ X.b ≤ 2*H) (hsc : X.M' = M ∧ X.u' = u ∧ X.big = big)
    (hbig : 0 ≤ big) (hraw : RawQ f 0 0 0 X D Y)
    (hE : EnergyQ f Ce 0 0 X D Y) (hP : PolyQ f 0 m K X D Y)
    (hg : GuardQ f 0 0 0 X D Y) :
    SmoothStep (X.restoration D f) M u H (|Ce| * u^2) (K*4*big^m) (2*u^2) (3*H+4+1) := by
  let _ : Nonempty (Sph n) := ⟨tilt f 0⟩
  let R := X.restoration D f
  have hRsc : R.M = M ∧ R.u = u := ⟨hsc.1,hsc.2.1⟩
  have heps := eps_le_two X hH hb.1
  have hraw' : ∃ N, R.raw.IsRegular Periods.plane 7 M u 32 N := by
    obtain ⟨N,hN⟩ := hraw.1
    rw [hsc.1,hsc.2.1] at hN
    exact ⟨N,regular_order (by decide) hu.le hN⟩
  have he : R.energyRaw.IsRegular Periods.plane 8 M u 33 (|Ce| * u^2) := by
    obtain ⟨hc,hL,hN⟩ := hE
    rw [abs_of_pos hc]
    rw [hsc.1,hsc.2.1] at hN
    rw [hsc.2.1] at hL
    exact (TermFamily.isRegular_iff _).mpr ⟨by exact_mod_cast hM,hL,hN⟩
  have hP' (B : ℂ) (hB : ‖B-(X.b : ℂ)‖ ≤ X.b/4) :
      (R.polyRaw B).IsRegular Periods.plane 8 M u 33 (K*4*big^m) := by
    obtain ⟨hL,hN,_⟩ := hP B hB
    rw [hsc.2.1] at hL
    rw [hsc.1,hsc.2.1,hsc.2.2] at hN
    refine (TermFamily.isRegular_iff _).mpr ⟨by exact_mod_cast hM,hL,hN.mono_budget ?_⟩
    have hs : X.eps^2 ≤ 4 := by nlinarith [heps.1,heps.2]
    gcongr
  have hshift : ‖R.shift‖ ≤ H := by
    have h' : R.strength - (X.b : ℂ) = R.shift := by
      change (X.b : ℂ) + R.shift - (X.b : ℂ) = R.shift
      ring
    change ‖R.strength - (X.b : ℂ)‖ ≤ X.b/4 at hg
    rw [h'] at hg
    linarith [hb.2]
  refine ⟨hRsc,hraw',regular_order (by decide) hu.le he,hg,hshift,
    strength_powers hH hb hg,fun B hB => regular_order (by decide) hu.le (hP' B hB),?_⟩
  intro B B' hB hB'
  have hBnd := (hP B hB).2.2 B' hB'
  rw [hsc.1,hsc.2.1] at hBnd
  have hreg : (R.polyRaw B-R.polyRaw B').IsRegular Periods.plane 8 M u 33
      (X.eps*u^2*‖B-B'‖) :=
    (TermFamily.isRegular_iff _).mpr ⟨by exact_mod_cast hM,
      local_sub ((TermFamily.isRegular_iff _).mp (hP' B hB)).2.1
        ((TermFamily.isRegular_iff _).mp (hP' B' hB')).2.1,hBnd⟩
  have hlow : (R.polyRaw B-R.polyRaw B').IsRegular Periods.plane 7 M u 32
      (X.eps*u^2*‖B-B'‖) := (regular_order (by decide) hu.le hreg).mono_exp hu (by norm_num)
  exact TermFamily.NormLe.mono_budget hlow.bound (by gcongr; exact heps.2)

end SigmaModel.CountTransfer
