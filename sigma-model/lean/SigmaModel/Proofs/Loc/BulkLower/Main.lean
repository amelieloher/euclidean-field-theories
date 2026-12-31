module

public import SigmaModel.Proofs.Loc.BulkLower.Scales
public import SigmaModel.Proofs.Loc.BulkLower.Pressure
public import SigmaModel.Proofs.Loc.BulkLower.PinError

/-! e.loc.bulk/lower, `LocBulkLower.Stmt` (L3181–L3200).
We extrapolate the two pin estimates using the separate convexity of L2771–L2779. -/

public section

namespace SigmaModel

open Real Filter

namespace LocBulkLower

private theorem pressure_at_depth {n L i m : ℕ} [NeZero L] [NeZero m] {β p c e : ℝ}
    (hn : 3 ≤ n) (hβ : 0 < β) (hp : IsPressure n β p) (hm : 3 ≤ m) (he : 0 ≤ e)
    (h₁ : Real.log (partitionFn β (towerSide L m i 0) (towerSide L m i 0) n) ≤
      (m : ℝ)^2 * (c + e))
    (h₂ : (2 * (m : ℝ))^2 * (c - e) ≤
      Real.log (partitionFn β (towerSide L (2*m) i 0) (towerSide L (2*m) i 0) n)) :
    c - 7 * e ≤ (L : ℝ) ^ (2 * i) * p := by
  let M := towerSide L m i 0
  let ℓ := (L : ℝ)^i
  have hℓ : 0 < ℓ := pow_pos (by exact_mod_cast NeZero.pos L) _
  have hM : (M : ℝ) = ℓ * m := by simp [M, ℓ, towerSide]
  have hM₃ : 3 ≤ M := by
    have hL : 0 < L := NeZero.pos L
    have hpow : 0 < L^i := pow_pos hL _
    simp only [M, towerSide, Nat.sub_zero]
    exact hm.trans (by nlinarith)
  have hM₂ : towerSide L (2*m) i 0 = 2*M := by simp [M, towerSide]; ring
  let instM : NeZero M := ⟨by omega⟩
  have he₀ : 0 ≤ e / ℓ^2 := by positivity
  have hsm : (M : ℝ)^2 * (c / ℓ^2 + e / ℓ^2) = (m : ℝ)^2 * (c + e) := by
    rw [hM]
    field_simp [hℓ.ne']
  have hlg : (2 * (M : ℝ))^2 * (c / ℓ^2 - e / ℓ^2) =
      (2 * (m : ℝ))^2 * (c - e) := by
    rw [hM]
    field_simp [hℓ.ne']
  have h := pressure_lower_of_squares (m := M) hn hβ hp hM₃ he₀
    (by rw [hsm]; exact h₁)
    (by rw [hlg]; simpa only [hM₂] using h₂)
  have h' : c - 7 * e ≤ ℓ^2 * p := by
    have hh : (c - 7 * e) / ℓ^2 ≤ p := by
      convert h using 1
      ring
    exact (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (mul_comm _ _)
  simpa only [ℓ, pow_mul, mul_assoc, mul_comm 2 i] using h'

end LocBulkLower

open LocBulkLower in
theorem LocBulkLower.proof_of (hLower : LocPinLower.Stmt) (hUpper : LocPinUpper.Stmt) :
    LocBulkLower.Stmt := by
  intro n L _ hn hL φ A F K σ C_L rate Croot hCL hreg hg hgeom hc₀ hcoef
    κ hκ₀ hκ hroot hsym
  obtain ⟨E₁, h₁⟩ := hLower n L hn hL φ A F K σ C_L rate Croot
    hCL hreg hg hgeom hc₀ hcoef κ hκ₀ hκ hroot hsym
  obtain ⟨E₂, h₂⟩ := hUpper n L hn hL φ A F K σ C_L rate Croot
    hCL hreg hg hgeom hc₀ hcoef κ hκ₀ hκ hroot hsym
  obtain ⟨D, hD, hdet⟩ := pinnedLog_error n F
  let E := max (max E₁ E₂) 25
  have hE₁ : E₁ ≤ E := by dsimp [E]; omega
  have hE₂ : E₂ ≤ E := by dsimp [E]; omega
  have hE : 25 ≤ E := le_max_right _ _
  refine ⟨E, ?_⟩
  intro P Dlog hP
  obtain ⟨C₁, b₁, hC₁, hb₁, hpin₁⟩ := h₁ P Dlog hP 1 1 zero_lt_one le_rfl 0
  obtain ⟨C₂, b₂, hC₂, hb₂, hpin₂⟩ := h₂ P Dlog hP 1 1 zero_lt_one le_rfl 0
  let C := C₁ + C₂ + 16 * D
  have hC : 0 < C := by dsimp [C]; positivity
  have hCL₀ : 0 < C_L := by linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((eventually_square C_L hCL₀).and
    (eventually_ge_atTop (max (max b₁ b₂) (stiffGamma n L))))
  refine ⟨7 * C, max 2 B, by positivity, by linarith [le_max_left (2 : ℝ) B], ?_⟩
  intro s β p b Y i hb₀ hY hp hrange hscale hb hprefix
  obtain ⟨⟨hb', hl, m, hm₄, hm, hmcut, hmrange, hmsize⟩, hlarge⟩ :=
    hB (b i) ((le_max_right _ _).trans hb)
  have hs := hscale
  obtain ⟨hsL, hsP, hsD, hH, hi, hri⟩ := hs
  have hγ := Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)
  have hβ : 0 < β := by
    have h := (hrange 0 (Nat.zero_le i)).1
    rw [hb₀] at h
    unfold StepScales.h stepH at h
    rw [hsL] at h
    have hnn : 0 ≤ stiffGamma n L * ((s.N - 0 : ℕ) : ℝ) := by positivity
    linarith
  let c := (Y i).vol + locGaussianBulk n (b i) (locAverageLog (κ i))
  let e := C * (b i)⁻¹ * log (b i)^E
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hnode (v : ℕ) [NeZero v] (hv : m ≤ v) (hv₂ : v ≤ 2*m) (hv₄ : 4 ∣ v) :
      |Real.log (partitionFn β (towerSide L v i 0) (towerSide L v i 0) n) -
        (v : ℝ)^2 * c| ≤ (v : ℝ)^2 * e := by
    have hv₃ := hm.trans hv
    have hv' : (m : ℝ) ≤ v := by exact_mod_cast hv
    have hv₀ : 0 < (v : ℝ) := by positivity
    have hasp : LocAspect 1 1 v v := by
      unfold LocAspect
      simp
    have hr : (max v v : ℝ) ≤ sqrt (b i) * log (b i)^(-12 : ℤ) := by
      rw [max_self]
      exact (show (v : ℝ) ≤ 2 * (m : ℝ) by exact_mod_cast hv₂).trans hmrange
    have hav : i = 0 ∨ K.IsAvailable s β b Y i (rectChain (towerSide L v i) (towerSide L v i)) := by
      rcases hprefix with h | h
      · exact Or.inl h
      · right
        apply locRectanglePrefix K s φ L v v i C_L β b Y hg h hi
        intro k hk
        have hcut := cutoff_bound hn (by rw [hsL]; exact hL) hH hi hk hb' hl
          (by rw [hsL]; exact (le_max_right _ _).trans hlarge) hri
        rw [hsL] at hcut
        have hbound : C_L * (s.M k : ℝ) ≤ (L : ℝ)^(i-k) * v := by
          calc
            _ ≤ C_L * (37 * log (b i)^2 * (L : ℝ)^(i-k)) := by gcongr
            _ = (L : ℝ)^(i-k) * (37 * C_L * log (b i)^2) := by ring
            _ ≤ _ := by gcongr; exact hmcut.trans hv'
        exact ⟨hbound, hbound⟩
    have hb₁' := (le_max_left b₁ b₂).trans ((le_max_left _ _).trans hlarge)
    have hb₂' := (le_max_right b₁ b₂).trans ((le_max_left _ _).trans hlarge)
    have hlow := hpin₁ s β b Y i v v hb₀ hY hrange hscale hb₁' hv₃ hv₃ hasp
      (Or.inl ⟨hv₄, hv₄⟩) hr hav
    have hupp := hpin₂ s β b Y i v v hb₀ hY hrange hscale hb₂' hv₃ hv₃ hasp
      (Or.inl ⟨hv₄, hv₄⟩) hr hav
    change _ - _ ≤ _ at hlow
    change _ ≤ _ + _ at hupp
    have hd := hdet (κ i) (hκ i) v hv₃ (b i) (by linarith) hl
    have hd' : |(v : ℝ) * v * (Y i).vol + locPinnedLog n (b i) (κ i) v v -
        (v : ℝ)^2 * c| ≤ D * log (b i) := by
      dsimp [c]
      convert hd using 2
      ring
    have hsize : b i ≤ 16 * (v : ℝ)^2 * log (b i)^24 := by
      refine hmsize.trans ?_
      gcongr
    exact pin_to_bulk (by linarith) hl hC₁.le hC₂.le hD.le hE₁ hE₂ hE hsize hlow hupp hd'
  let instM : NeZero m := ⟨by omega⟩
  have hsmall := (abs_le.mp (hnode m le_rfl (by omega) hm₄)).2
  have hm₂₄ : 4 ∣ 2*m := by
    obtain ⟨k, hk⟩ := hm₄
    exact ⟨2*k, by rw [hk]; ring⟩
  have hbig := (abs_le.mp (hnode (2*m) (by omega) le_rfl hm₂₄)).1
  have hfinal := pressure_at_depth (i := i) (L := L) (c := c) hn hβ hp hm he
    (by linarith only [hsmall])
    (by push_cast at hbig; linarith only [hbig])
  change c - (7 * C * (b i)⁻¹ * log (b i)^E) ≤ _
  dsimp [e] at hfinal
  linarith only [hfinal]

end SigmaModel

