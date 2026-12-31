module

public import KPZ.Proofs.Sec11.Window.Attainment
import KPZ.Proofs.Sec11.Window.EndPieces

/-! # The joint time and space modulus on a window -/

open Set

namespace KPZ.WindowProof

private theorem perturb_bounds {s t s' t' : ℝ} {x y x' y' : Plane} {τ : ℝ}
    (h : |s-s'| + |t-t'| + ‖x-x'‖ + ‖y-y'‖ ≤ τ) :
    |s-s'| ≤ τ ∧ |t-t'| ≤ τ ∧ ‖x-x'‖ ≤ τ ∧ ‖y-y'‖ ≤ τ := by
  have hs := abs_nonneg (s-s')
  have ht := abs_nonneg (t-t')
  have hx := norm_nonneg (x-x')
  have hy := norm_nonneg (y-y')
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ends_le {ζ M s t s' t' : ℝ} (hζ : 0 < ζ)
    (hsmall : 16*ζ*M < 1) (hM : 1 ≤ M) (hd : 1/M ≤ t-s)
    (hs : |s-s'| ≤ ζ) (ht : |t-t'| ≤ ζ) :
    let u := max s s' + ζ
    let v := min t t' - ζ
    ζ ≤ u-s ∧ u-s ≤ 2*ζ ∧ ζ ≤ u-s' ∧ u-s' ≤ 2*ζ ∧
    ζ ≤ t-v ∧ t-v ≤ 2*ζ ∧ ζ ≤ t'-v ∧ t'-v ≤ 2*ζ ∧ u < v := by
  intro u v
  have hM0 : 0 < M := by linarith
  have hk : 16*ζ < t-s := ((lt_div_iff₀ hM0).mpr hsmall).trans_le hd
  have hsu : max s s' ≤ s+ζ :=
    max_le (by linarith) (by linarith [(abs_le.mp hs).1])
  have hsu' : max s s' ≤ s'+ζ :=
    max_le (by linarith [(abs_le.mp hs).2]) (by linarith)
  have htv : t-ζ ≤ min t t' :=
    le_min (by linarith) (by linarith [(abs_le.mp ht).2])
  have htv' : t'-ζ ≤ min t t' :=
    le_min (by linarith [(abs_le.mp ht).1]) (by linarith)
  have hs₁ := le_max_left s s'
  have hs₂ := le_max_right s s'
  have ht₁ := min_le_left t t'
  have ht₂ := min_le_right t t'
  dsimp only [u,v]
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem short_compare {L : Landscape} {a d α β U M s t s' t' ζ : ℝ}
    (hd8 : d ≤ 8) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hG : ∀ s t : ℝ, ∀ hst : s < t, s ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      ∀ x y : Plane, |landscapeGain L s t hst x y| ≤
        U * (t-s) ^ β * (1 + ‖x‖ + ‖y‖) ^ α)
    (hC : ∀ s u t : ℝ, ∀ hsu : s < u, ∀ hut : u < t,
      s ∈ Icc a (a+d) → u ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      HasMaxCompositionAt L s u t hsu hut)
    (hst : s < t) (hst' : s' < t')
    (hs : s ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d))
    (hs' : s' ∈ Icc a (a+d)) (ht' : t' ∈ Icc a (a+d))
    (hm : 1/M ≤ t-s) (hsmall : 16*ζ*M < 1)
    {x y x' y' : Plane} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hx' : ‖x'‖ ≤ M) (hy' : ‖y'‖ ≤ M)
    (hds : |s-s'| ≤ ζ^3) (hdt : |t-t'| ≤ ζ^3)
    (hdx : ‖x-x'‖ ≤ ζ^3) (hdy : ‖y-y'‖ ≤ ζ^3) :
    landscapeValue L s t hst x y - landscapeValue L s' t' hst' x' y' ≤
      10^15 * (U*M)^6 * ζ ^ β := by
  have hζ3 : ζ^3 ≤ ζ := pow_le_of_le_one hζ.le hζ1 (by decide)
  let u := max s s' + ζ
  let v := min t t' - ζ
  obtain ⟨hu₁, hu₂, hu₃, hu₄, hv₁, hv₂, hv₃, hv₄, huv⟩ :=
    ends_le hζ hsmall hM hm (hds.trans hζ3) (hdt.trans hζ3)
  have hsu : s < u := sub_pos.mp (hζ.trans_le hu₁)
  have hsu' : s' < u := sub_pos.mp (hζ.trans_le hu₃)
  have hvt : v < t := sub_pos.mp (hζ.trans_le hv₁)
  have hvt' : v < t' := sub_pos.mp (hζ.trans_le hv₃)
  have hu : u ∈ Icc a (a+d) := ⟨hs.1.trans hsu.le, huv.le.trans (hvt.le.trans ht.2)⟩
  have hv : v ∈ Icc a (a+d) := ⟨hu.1.trans huv.le, hvt.le.trans ht.2⟩
  obtain ⟨p, hp⟩ := (hC s u t hsu (huv.trans hvt) hs hu ht x y).2
  obtain ⟨q, hq⟩ := (hC u v t huv hvt hu hv ht p y).2
  have hfull : landscapeValue L s u hsu x p + landscapeValue L u v huv p q +
        landscapeValue L v t hvt q y = landscapeValue L s t hst x y := by
    change landscapeValue L s u hsu x p + landscapeValue L u t (huv.trans hvt) p y = _ at hp
    change landscapeValue L u v huv p q + landscapeValue L v t hvt q y = _ at hq
    rw [add_assoc, hq, hp]
  have hsup := (hC s' u t' hsu' (huv.trans hvt') hs' hu ht' x' y').1 p
  have hsup' := (hC u v t' huv hvt' hu hv ht' p y').1 q
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hg {r w : ℝ} (h : r < w) (hr : r ∈ Icc a (a+d)) (hw : w ∈ Icc a (a+d))
      (x y : Plane) := coarse_gain hd8 hα1 hβ hβ1 hU0 hG h hr hw x y
  have hdisp := three_piece_displacement hsu huv hvt hU hM hm
    (by linarith [hs.1, ht.2]) hx hy hfull.ge (hg hst hs ht x y) (hg hsu hs hu x p)
    (hg huv hu hv p q) (hg hvt hv ht q y)
  let R := 1000002 * (U*M)^3
  have hUM : 1 ≤ U*M := one_le_mul_of_one_le_of_one_le hU hM
  have hUM3 := one_le_pow₀ (n := 3) hUM
  have hM3 : M ≤ (U*M)^3 :=
    (le_mul_of_one_le_left (show 0 ≤ M by linarith) hU).trans (le_self_pow₀ hUM (by norm_num))
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hpR : ‖p‖ ≤ R := by
    dsimp [R]
    linarith only [(abs_le.mp (abs_norm_sub_norm_le x p)).1, hx,
      hdisp, norm_nonneg (q-y), hM3, hUM3]
  have hqR : ‖q‖ ≤ R := by
    dsimp [R]
    linarith only [(abs_le.mp (abs_norm_sub_norm_le q y)).2, hy,
      hdisp, norm_nonneg (x-p), hM3, hUM3]
  have hxp : ‖x-p‖ ≤ R := by dsimp [R]; linarith only [hdisp, norm_nonneg (q-y), hUM3]
  have hqy : ‖q-y‖ ≤ R := by dsimp [R]; linarith only [hdisp, norm_nonneg (x-p), hUM3]
  have hxp' : ‖x'-p‖ ≤ R := by
    have hrs := (abs_le.mp (abs_norm_sub_norm_le (x-p) (x'-p))).1
    rw [show (x-p)-(x'-p) = x-x' by abel] at hrs
    dsimp [R]
    linarith only [hrs, hdx, hζ3, hζ1, hdisp, norm_nonneg (q-y), hUM3]
  have hqy' : ‖q-y'‖ ≤ R := by
    have hrs := (abs_le.mp (abs_norm_sub_norm_le (q-y) (q-y'))).1
    rw [show (q-y)-(q-y') = -(y-y') by abel, norm_neg] at hrs
    dsimp [R]
    linarith only [hrs, hdy, hζ3, hζ1, hdisp, norm_nonneg (x-p), hUM3]
  let B := 1 + M + R
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hw (z w : Plane) (hh : ‖z‖+‖w‖ ≤ M+R) :
      (1+‖z‖+‖w‖)^α ≤ B^α := Real.rpow_le_rpow (by positivity) (by dsimp [B]; linarith) hα
  have hleft : |landscapeValue L s u hsu x p - landscapeValue L s' u hsu' x' p| ≤
      (4 * U * B + 2 * R^2) * ζ ^ β := by
    have hdn := abs_norm_sub_norm_le (x-p) (x'-p)
    rw [show (x-p)-(x'-p)=x-x' by abel] at hdn
    have hdt' : |(u-s)-(u-s')| ≤ ζ^3 := by
      rw [show (u-s)-(u-s')=s'-s by ring, abs_sub_comm]
      exact hds
    have hg₁ := (hG s u hsu hs hu x p).trans
      (mul_le_mul_of_nonneg_left (hw x p (add_le_add hx hpR)) (by positivity))
    have hg₂ := (hG s' u hsu' hs' hu x' p).trans
      (mul_le_mul_of_nonneg_left (hw x' p (add_le_add hx' hpR)) (by positivity))
    have he := end_piece_difference (d := u-s) (e := u-s') hα1 hβ hβ1 hU0 hζ hζ1 hB hR hu₁ hu₂ hu₃ hu₄
      (norm_nonneg _) (norm_nonneg _) hxp hxp' (hdn.trans hdx) hdt' hg₁ hg₂
    simpa only [landscapeGain, add_sub_cancel_right] using he
  have hright : |landscapeValue L v t hvt q y - landscapeValue L v t' hvt' q y'| ≤
      (4 * U * B + 2 * R^2) * ζ ^ β := by
    have hdn := abs_norm_sub_norm_le (q-y) (q-y')
    rw [show (q-y)-(q-y')=-(y-y') by abel, norm_neg] at hdn
    have hdt' : |(t-v)-(t'-v)| ≤ ζ^3 := by
      rw [show (t-v)-(t'-v)=t-t' by ring]
      exact hdt
    have hg₁ := (hG v t hvt hv ht q y).trans
      (mul_le_mul_of_nonneg_left (hw q y
        (by simpa only [add_comm] using add_le_add hqR hy)) (by positivity))
    have hg₂ := (hG v t' hvt' hv ht' q y').trans
      (mul_le_mul_of_nonneg_left (hw q y'
        (by simpa only [add_comm] using add_le_add hqR hy')) (by positivity))
    have he := end_piece_difference (d := t-v) (e := t'-v) hα1 hβ hβ1 hU0 hζ hζ1 hB hR hv₁ hv₂ hv₃ hv₄
      (norm_nonneg _) (norm_nonneg _) hqy hqy' (hdn.trans hdy) hdt' hg₁ hg₂
    simpa only [landscapeGain, add_sub_cancel_right] using he
  have htotal : landscapeValue L s t hst x y - landscapeValue L s' t' hst' x' y' ≤
      2 * (4 * U * B + 2 * R^2) * ζ ^ β := by
    exact (by linarith only [hfull, hsup, hsup', (le_abs_self _).trans hleft, (le_abs_self _).trans hright])
  refine htotal.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hζ.le β))
  have hB' : B ≤ 1000004 * (U*M)^3 := by dsimp [B,R]; linarith
  have hU' : U ≤ (U*M)^3 := (le_mul_of_one_le_right hU0 hM).trans (le_self_pow₀ hUM (by norm_num))
  have hUB := mul_le_mul hU' hB' (show 0 ≤ B by linarith) (by positivity : 0 ≤ (U*M)^3)
  have hR' : R^2 = (1000002 : ℝ)^2 * (U*M)^6 := by dsimp [R]; ring
  nlinarith only [hUB, hR', show 0 ≤ (U*M)^6 by positivity]

/-- Window modulus from the gain and attained composition bounds. -/
public theorem window_modulus_of_gain {L : Landscape} {a d α β U : ℝ}
    (hd8 : d ≤ 8) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hU : 2 ≤ U)
    (hG : ∀ s t : ℝ, ∀ hst : s < t, s ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      ∀ x y : Plane, |landscapeGain L s t hst x y| ≤
        U * (t-s) ^ β * (1 + ‖x‖ + ‖y‖) ^ α)
    (hC : ∀ s u t : ℝ, ∀ hsu : s < u, ∀ hut : u < t,
      s ∈ Icc a (a+d) → u ∈ Icc a (a+d) → t ∈ Icc a (a+d) →
      HasMaxCompositionAt L s u t hsu hut)
    (M s t s' t' : ℝ) (hst : s < t) (hst' : s' < t') (hM : 1 ≤ M)
    (hs : s ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d))
    (hs' : s' ∈ Icc a (a+d)) (ht' : t' ∈ Icc a (a+d))
    (hm : 1/M ≤ t-s) (hm' : 1/M ≤ t'-s')
    (x y x' y' : Plane) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hx' : ‖x'‖ ≤ M) (hy' : ‖y'‖ ≤ M)
    (τ : ℝ) (hτeq : τ = |s-s'| + |t-t'| + ‖x-x'‖ + ‖y-y'‖) (hτ1 : τ ≤ 1) :
    |landscapeValue L s t hst x y - landscapeValue L s' t' hst' x' y'| ≤
      (U*M) ^ (56 : ℝ) * τ ^ (β/3) := by
  have hτ0 : 0 ≤ τ := by rw [hτeq]; positivity
  obtain ⟨hds, hdt, hdx, hdy⟩ := perturb_bounds hτeq.ge
  rcases hτ0.eq_or_lt with hτz | hτ
  · have hs0 : s = s' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hds.trans hτz.ge) (abs_nonneg _)))
    have ht0 : t = t' := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hdt.trans hτz.ge) (abs_nonneg _)))
    have hx0 : x = x' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hdx.trans hτz.ge) (norm_nonneg _)))
    have hy0 : y = y' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hdy.trans hτz.ge) (norm_nonneg _)))
    subst s' t' x' y'
    rw [sub_self, abs_zero, ← hτz, Real.zero_rpow (by positivity : β/3 ≠ 0), mul_zero]
  let ζ := τ ^ (1/3 : ℝ)
  have hζ : 0 < ζ := Real.rpow_pos_of_pos hτ _
  have hζ1 : ζ ≤ 1 := Real.rpow_le_one hτ0 hτ1 (by norm_num)
  have hζ3 : ζ^3 = τ := by
    rw [← Real.rpow_natCast]
    dsimp [ζ]
    rw [← Real.rpow_mul hτ0]
    norm_num
  have hζp : ζ ^ β = τ ^ (β/3) := by
    dsimp [ζ]
    rw [← Real.rpow_mul hτ0, show (1/3 : ℝ)*β = β/3 by ring]
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hUM : 2 ≤ U*M := hU.trans (le_mul_of_one_le_right hU0 hM)
  have hUM1 : 1 ≤ U*M := by linarith
  have hbound :
      |landscapeValue L s t hst x y - landscapeValue L s' t' hst' x' y'| ≤
        10^15 * (U*M)^6 * ζ ^ β := by
    by_cases hlarge : 1 ≤ 16*ζ*M
    · have hζβ : ζ ≤ ζ^β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hζ hζ1 hβ1
      have hh : 1 ≤ 16*M*ζ^β := hlarge.trans (by
        have := mul_le_mul_of_nonneg_left hζβ (show 0 ≤ 16*M by positivity)
        linarith only [this])
      have h₁ := coarse_value hst x y hU1 hM hm hx hy
        (coarse_gain hd8 hα1 hβ.le hβ1 hU0 hG hst hs ht x y)
      have h₂ := coarse_value hst' x' y' hU1 hM hm' hx' hy'
        (coarse_gain hd8 hα1 hβ.le hβ1 hU0 hG hst' hs' ht' x' y')
      refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
      have h₃ := le_mul_of_one_le_right (show 0 ≤ 52*(U*M)^3 by positivity) hh
      have h₄ : M ≤ (U*M)^3 :=
        (le_mul_of_one_le_left (show 0 ≤ M by positivity) hU1).trans
          (le_self_pow₀ hUM1 (by norm_num))
      have h₅ := mul_le_mul_of_nonneg_right h₄
        (show 0 ≤ 832*(U*M)^3*ζ^β by positivity)
      nlinarith only [h₃, h₅, show 0 ≤ (U*M)^6*ζ^β by positivity]
    · have hh := lt_of_not_ge hlarge
      rw [abs_le]
      rw [← hζ3] at hds hdt hdx hdy
      constructor
      · have hb := short_compare hd8 hα hα1 hβ.le hβ1 hU1 hM hζ hζ1 hG hC hst' hst
          hs' ht' hs ht hm' hh hx' hy' hx hy
          (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
          (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
        linarith only [hb]
      · exact short_compare hd8 hα hα1 hβ.le hβ1 hU1 hM hζ hζ1 hG hC hst hst'
          hs ht hs' ht' hm hh hx hy hx' hy' hds hdt hdx hdy
  rw [← hζp]
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hζ.le β))
  have hpow : (10 : ℝ)^15 ≤ (U*M)^50 := by
    calc (10 : ℝ)^15 ≤ 2^50 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ (U*M)^50 * (U*M)^6 := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by
      rw [← pow_add]
      exact (Real.rpow_natCast (U*M) 56).symm

end KPZ.WindowProof
