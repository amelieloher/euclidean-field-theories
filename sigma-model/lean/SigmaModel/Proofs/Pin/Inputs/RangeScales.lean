module

public import SigmaModel.Proofs.Pin.Inputs.Range
public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! The geometric summation of primitive radii, L4699. The structural constant
is uniform in the accuracy, the orders and the stiffness tolerance. -/

public section

namespace SigmaModel.PinInputs

open SpinPredictionBounds

private theorem log_lag_bound {n L i k : ℕ} {β M b B B' : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hik : i ≤ k)
    (hM : 0 ≤ M) (hclose : |b-B| ≤ M) (hB : 2*M+4 ≤ B)
    (hBk : 1 ≤ B') (hi : IsRemaining n β ((L:ℝ)^i) B)
    (hk : IsRemaining n β ((L:ℝ)^k) B') :
    Real.log b ≤ 2 * (1 + 2*stiffGamma n L) * (1+Real.log B') * (1+(k-i : ℕ)) := by
  have hγ := (gamma_pos hn hL).le
  have hlog := log_comparison hM hB hclose
  have hgap := (remaining_spacing hn hL hi hk hik hBk).2
  have hanti := remaining_anti hn hL hi hk hik
  have hpos : 0 < B' := by linarith
  have hlogdiff := Real.log_le_sub_one_of_pos (div_pos (hpos.trans_le hanti) hpos)
  rw [Real.log_div (hpos.trans_le hanti).ne' hpos.ne', ← div_self hpos.ne', ← sub_div]
    at hlogdiff
  have hle : Real.log B - Real.log B' ≤ 2*stiffGamma n L*(k-i : ℕ) :=
    hlogdiff.trans ((div_le_self (sub_nonneg.mpr hanti) hBk).trans hgap)
  have hσ : 0 ≤ Real.log B' := Real.log_nonneg hBk
  have hlag : 0 ≤ ((k-i : ℕ) : ℝ) := by positivity
  calc
    Real.log b ≤ 2*(1+Real.log B) := by linarith [hlog.2.2.2.2.2.2]
    _ ≤ 2*(1+Real.log B' + 2*stiffGamma n L*(k-i : ℕ)) := by linarith
    _ ≤ _ := by
      have ha : 1 + Real.log B' + 2*stiffGamma n L*(k-i : ℕ) ≤
          (1 + 2*stiffGamma n L)*(1+Real.log B')*(1+(k-i : ℕ)) := by
        nlinarith only [mul_nonneg hγ hσ, mul_nonneg hσ hlag,
          mul_nonneg hγ (mul_nonneg hσ hlag), hγ, hlag]
      linarith

private theorem radius_term_bound {u D σ z v t : ℝ}
    (hu : 0 ≤ u) (_hD : 0 ≤ D) (hσ : 1 ≤ σ) (hz : 1 ≤ z)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hle : t ≤ D*σ*z) :
    u*(t^22+v) ≤ (D^22+v)*σ^22*(u*z^22) := by
  have hp := pow_le_pow_left₀ ht hle 22
  rw [mul_pow,mul_pow] at hp
  have hσp : 1 ≤ σ^22 := one_le_pow₀ hσ
  have hzp : 1 ≤ z^22 := one_le_pow₀ hz
  have hv' : v ≤ v*σ^22*z^22 :=
    (le_mul_of_one_le_right hv hσp).trans
      (le_mul_of_one_le_right (by positivity) hzp)
  have he := add_le_add hp hv'
  calc
    _ ≤ u*(D^22*σ^22*z^22+v*σ^22*z^22) := mul_le_mul_of_nonneg_left he hu
    _ = _ := by
      generalize D^22 = a
      generalize σ^22 = b
      generalize z^22 = c
      ring

theorem range_radii (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ (k : ℕ) (β M : ℝ) (b B : ℕ → ℝ), 0 ≤ M →
      2*M+4 ≤ B k → (∀ i ≤ k, IsRemaining n β ((L:ℝ)^i) (B i) ∧ |b i-B i| ≤ M) →
      ∃ r : ℕ → ℝ, 0 ≤ r k ∧
        (∀ i < k, r (i+1) + (L:ℝ)^i * (Real.log (b i)^22 + L + 2) ≤ r i) ∧
        ∀ i ≤ k, r i ≤ Cr * (L:ℝ)^k * (1+Real.log (B k))^30 := by
  obtain ⟨G,hG,hgeom⟩ := CostLiftOne.geometric_lag_sum 22
  let D := 2*(1+2*stiffGamma n L)
  have hD : 0 < D := by dsimp [D]; positivity [gamma_pos hn hL]
  let Cr := (D^22 + L + 2)*G
  refine ⟨Cr,by dsimp [Cr]; positivity,?_⟩
  intro k β M b B hM hBk hsc
  let σ := 1+Real.log (B k)
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [Real.log_nonneg (by linarith : 1 ≤ B k)]
  let c := fun i => (L:ℝ)^i * (Real.log (b i)^22 + L + 2)
  have hc (i : ℕ) : 0 ≤ c i := by dsimp [c]; positivity
  let r := fun i => ∑ j ∈ Finset.Ico i k, c j
  refine ⟨r,by simp [r],?_,?_⟩
  · intro i hi
    simp only [r, Finset.sum_Ico_eq_sub _ hi.le, Finset.sum_Ico_eq_sub _ (by omega : i+1≤k),
      Finset.sum_range_succ, c]
    linarith
  · intro i hi
    have hbound (j : ℕ) (hj : j < k) :
        c j ≤ (D^22 + L + 2)*σ^22 * ((L:ℝ)^j * (1+(k-j : ℕ))^22) := by
      have hBj := hBk.trans (remaining_anti hn hL (hsc j hj.le).1 (hsc k le_rfl).1 hj.le)
      have hlog := log_lag_bound hn hL hj.le hM (hsc j hj.le).2 hBj
        (by linarith : 1 ≤ B k) (hsc j hj.le).1 (hsc k le_rfl).1
      have hb := (log_comparison hM hBj (hsc j hj.le).2).1
      have he := radius_term_bound (u := (L:ℝ)^j) (D := D) (σ := σ)
        (z := 1+((k-j : ℕ):ℝ)) (v := (L:ℝ)+2) (t := Real.log (b j))
        (by positivity) hD.le hσ (by linarith [Nat.cast_nonneg (α := ℝ) (k-j)])
        (by positivity) (Real.log_nonneg hb.le) hlog
      simpa only [c, add_assoc] using he
    calc
      r i ≤ ∑ j ∈ Finset.range k, c j :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun j _ _ => hc j)
      _ ≤ ∑ j ∈ Finset.range k,
          (D^22 + L + 2)*σ^22 * ((L:ℝ)^j * (1+(k-j : ℕ))^22) :=
        Finset.sum_le_sum fun j hj => hbound j (Finset.mem_range.mp hj)
      _ ≤ (D^22 + L + 2)*σ^22*(G*(L:ℝ)^k) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hgeom L k hL) (by positivity)
      _ ≤ Cr * (L:ℝ)^k * σ^30 := by
        have he : (D^22 + L + 2)*σ^22*(G*(L:ℝ)^k) = Cr * (L:ℝ)^k * σ^22 := by
          dsimp only [Cr]
          generalize D^22 + (L:ℝ) + 2 = a
          generalize σ^22 = b
          generalize (L:ℝ)^k = c
          ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ (by decide)) (by positivity)

/-- The margin controls every earlier collar at its own stiffness. -/
theorem range_margin (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (Cr : ℝ) (hCr : 0 < Cr) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ (m k j : ℕ) (β Pper : ℝ) (B : ℕ → ℝ),
      k ≤ m → m < j → 2 ≤ Pper → B₀ ≤ B m →
      (∀ i ≤ m, IsRemaining n β ((L:ℝ)^i) (B i)) →
      B m ^ Pper ≤ (L:ℝ)^(j-m) →
      Cr*(L:ℝ)^k*(1+Real.log (B k))^30 ≤ (L:ℝ)^j := by
  obtain ⟨G,hG,hgeom⟩ := CostLiftOne.geometric_lag_sum 30
  let D := 1+2*(1+2*stiffGamma n L)
  have hD : 1 ≤ D := by dsimp [D]; linarith [gamma_pos hn hL]
  let C := Cr*D^30*G
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    (Tools.eventually_log_rpow_le 30 (a := 1) (ε := 1) zero_lt_one zero_lt_one)
  let B₀ := max (Real.exp 1) (max 4 (max T (C*2^30)))
  refine ⟨B₀, (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le (le_max_left _ _),?_⟩
  intro m k j β Pper B hkm hmj hP hB hsc hmargin
  have hB' : 4 ≤ B m := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hBk : 4 ≤ B k := hB'.trans (remaining_anti hn hL (hsc k hkm) (hsc m le_rfl) hkm)
  have hlog := log_lag_bound hn hL hkm (le_refl (0:ℝ)) (by simp : |B k - B k| ≤ 0)
    (by linarith : 2*0+4 ≤ B k) (by linarith : 1 ≤ B m) (hsc k hkm) (hsc m le_rfl)
  let σ := 1+Real.log (B m)
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith [Real.log_nonneg (by linarith : 1 ≤ B m)]
  have hlag : 1 ≤ (1+((m-k : ℕ):ℝ)) := by
    linarith [Nat.cast_nonneg (α := ℝ) (m-k)]
  have hlogs : 1+Real.log (B k) ≤ D*σ*(1+(m-k : ℕ)) := by
    have he : 1 ≤ σ*(1+((m-k : ℕ):ℝ)) := one_le_mul_of_one_le_of_one_le hσ hlag
    dsimp [D]
    change Real.log (B k) ≤ 2*(1+2*stiffGamma n L)*σ*(1+(m-k : ℕ)) at hlog
    linarith only [he,hlog]
  have hp := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ B k)])
    hlogs 30
  rw [mul_pow,mul_pow] at hp
  have hgeom' : (L:ℝ)^k*(1+(m-k : ℕ))^30 ≤ G*(L:ℝ)^m := by
    rcases eq_or_lt_of_le hkm with rfl | hk
    · simp only [Nat.sub_self, Nat.cast_zero, add_zero, one_pow, mul_one]
      exact le_mul_of_one_le_left (by positivity) hG
    · exact (Finset.single_le_sum (f := fun i => (L:ℝ)^i*(1+(m-i : ℕ))^30)
        (fun i _ => by positivity) (Finset.mem_range.mpr hk)).trans (hgeom L m hL)
  have hmain : Cr*(L:ℝ)^k*(1+Real.log (B k))^30 ≤ C*σ^30*(L:ℝ)^m := calc
    _ ≤ Cr*(L:ℝ)^k*(D^30*σ^30*(1+(m-k : ℕ))^30) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (Cr*D^30*σ^30)*((L:ℝ)^k*(1+(m-k : ℕ))^30) := by
      generalize D^30 = a
      generalize σ^30 = b
      generalize (1+((m-k : ℕ):ℝ))^30 = c
      generalize (L:ℝ)^k = d
      ring
    _ ≤ (Cr*D^30*σ^30)*(G*(L:ℝ)^m) := mul_le_mul_of_nonneg_left hgeom' (by positivity)
    _ = _ := by
      dsimp only [C]
      generalize D^30 = a
      generalize σ^30 = b
      generalize (L:ℝ)^m = c
      ring
  have hlogm : 1 ≤ Real.log (B m) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hB)
  have hσlog : σ ≤ 2*Real.log (B m) := by dsimp [σ]; linarith only [hlogm]
  have hsmall := hT (B m) ((le_max_left ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans hB)))
  rw [show (30:ℝ) = ((30:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
    one_mul] at hsmall
  have hpow := pow_le_pow_left₀ (by linarith only [hσ] : 0 ≤ σ) hσlog 30
  rw [mul_pow] at hpow
  have hC' : C*2^30 ≤ B m := (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans hB))
  have hsmall' : C*σ^30 ≤ (B m)^2 := calc
    _ ≤ C*(2^30*Real.log (B m)^30) := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C*2^30*Real.log (B m)^30 := (mul_assoc C (2^30) _).symm
    _ ≤ B m * B m := mul_le_mul hC' hsmall (by positivity) (by linarith only [hB'])
    _ = _ := by rw [pow_two]
  refine hmain.trans ?_
  calc
    _ ≤ (B m)^2*(L:ℝ)^m := mul_le_mul_of_nonneg_right hsmall' (by positivity)
    _ ≤ (L:ℝ)^(j-m)*(L:ℝ)^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB'])
        (by simpa using hP)).trans hmargin
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hmj.le]

end SigmaModel.PinInputs

