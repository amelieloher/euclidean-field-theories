module

public import KPZ.Proofs.Sec11.Kernels.ModulusSpace
public import KPZ.Proofs.Sec11.Kernels.ModulusTime

/-! The deterministic bound on a lattice and its extension to the spatial modulus. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

private noncomputable def spatialFactor (D : ℝ) : ℝ :=
  4 * (4 + 20 * D ^ 2) + (4 + 20 * D ^ 2) ^ 2

public noncomputable def modulusFactor (D : ℝ) : ℝ :=
  12 * (2 * spatialFactor D + 4) + 18

public theorem modulusFactor_pos (D : ℝ) : 0 < modulusFactor D := by
  unfold modulusFactor spatialFactor
  positivity

private theorem grid_compare (W : KernelScale Cw) {J : Finset ℝ} {M D V α δ ρ u v : ℝ} {ω : W.Ω}
    (hT : 0 < W.T) (hM : 1 ≤ M) (hD : 1 ≤ D) (hV : 1 ≤ V)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ' : 3 * δ / 4 ≤ 1) (hq : δ / 4 ≤ 1 / 3)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hu : u ∈ J) (hv : v ∈ J) (huv : u < v)
    (hD' : ∀ a b : ℝ, a ∈ J → b ∈ J → b - a ≤ D)
    (hspacing : ∀ a b : ℝ, a ∈ J → b ∈ J → a < b → W.T * a + 2 ≤ W.T * b)
    (hG : ∀ a b : ℝ, a ∈ J → b ∈ J → a < b →
      weightedGain α (fun x y => W.gain η a b x y ω) ≤ ENNReal.ofReal (V * (b - a) ^ (3 * δ / 4)))
    (hE : ∀ a c b : ℝ, a ∈ J → c ∈ J → b ∈ J → a < c → c < b →
      ∀ x y : Plane, ‖x‖ < M → ‖y‖ < M → OnGrid W.T M x y →
        |W.landscape η a b x y ω - cutMaximum W η a c b x y ω| ≤ ρ ^ (δ / 4))
    {a a' b b' : ℝ} (ha : a ∈ J) (ha' : a' ∈ J) (hb : b ∈ J) (hb' : b' ∈ J)
    (hau : ρ ^ (1 / 3 : ℝ) ≤ u - a ∧ u - a ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (ha'u : ρ ^ (1 / 3 : ℝ) ≤ u - a' ∧ u - a' ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (hvb : ρ ^ (1 / 3 : ℝ) ≤ b - v ∧ b - v ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (hvb' : ρ ^ (1 / 3 : ℝ) ≤ b' - v ∧ b' - v ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (haa : |a - a'| ≤ ρ) (hbb : |b - b'| ≤ ρ)
    {x y x' y' : Plane} (hx : ‖x‖ < M) (hy : ‖y‖ < M) (hx' : ‖x'‖ < M) (hy' : ‖y'‖ < M)
    (hxy : OnGrid W.T M x y) (hxy' : OnGrid W.T M x' y')
    (hd : ‖x - x'‖ + ‖y - y'‖ ≤ ρ) :
    |W.landscape η a b x y ω - W.landscape η a' b' x' y' ω| ≤
      (2 * spatialFactor D + 4) * M ^ 2 * V ^ 2 * ρ ^ (δ / 4) := by
  let R := 2 + 20 * D ^ 2
  let e := ρ ^ (δ / 4)
  have he : 0 < e := Real.rpow_pos_of_pos hρ _
  have hσ := Real.rpow_pos_of_pos hρ (1 / 3 : ℝ)
  have hau₀ := sub_pos.1 (hσ.trans_le hau.1)
  have ha'u₀ := sub_pos.1 (hσ.trans_le ha'u.1)
  have hvb₀ := sub_pos.1 (hσ.trans_le hvb.1)
  have hvb'₀ := sub_pos.1 (hσ.trans_le hvb'.1)
  have hV0 := zero_lt_one.trans_le hV
  have hlong (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) :
      weightedGain α (fun x y => W.gain η s t x y ω) ≤ ENNReal.ofReal (D * V) := by
    refine (hG s t hs ht hst).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm D V]
    exact mul_le_mul_of_nonneg_left (duration_weight (by positivity) hδ' (sub_pos.2 hst) hD
      (hD' s t hs ht)) hV0.le
  have hshort (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hst : s < t)
      (hd : t - s ≤ 2 * ρ ^ (1 / 3 : ℝ)) :
      weightedGain α (fun x y => W.gain η s t x y ω) ≤ ENNReal.ofReal (2 * V * e) := by
    refine (hG s t hs ht hst).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_comm 2 V, mul_assoc]
    exact mul_le_mul_of_nonneg_left (short_duration_weight hδ hδ' (sub_nonneg.2 hst.le) hρ hd) hV0.le
  have hcut (s c t : ℝ) (hs : s ∈ J) (hc : c ∈ J) (ht : t ∈ J) (hsc : s < c) (hct : c < t)
      (x y : Plane) (hx : ‖x‖ < M) (hy : ‖y‖ < M) (hxy : OnGrid W.T M x y) :
      CutApprox W η s c t x y ω (R * M * V) e :=
    cutApprox_of_error W hT (hspacing s c hs hc hsc) (hspacing c t hc ht hct)
      hD (hD' s t hs ht) hM hV hα hx hy (hlong s c hs hc hsc) (hlong c t hc ht hct)
      (hE s c t hs hc ht hsc hct x y hx hy hxy)
  have hmix : OnGrid W.T M x' y := onGrid_mix hxy' hxy
  have hh₁ := move_start W hM hV (show 0 ≤ R by dsimp [R]; positivity) hρ hρ'
    hq hα hau.1 ha'u.1 haa (by linarith [norm_nonneg (y - y')]) hx hx'
    (hshort a u ha hu hau₀ hau.2) (hshort a' u ha' hu ha'u₀ ha'u.2)
    (hcut a u b ha hu hb hau₀ (huv.trans hvb₀) x y hx hy hxy)
    (hcut a' u b ha' hu hb ha'u₀ (huv.trans hvb₀) x' y hx' hy hmix)
  have hh₂ := move_end W hM hV (show 0 ≤ R by dsimp [R]; positivity) hρ hρ'
    hq hα hvb.1 hvb'.1 hbb (by linarith [norm_nonneg (x - x')]) hy hy'
    (hshort v b hv hb hvb₀ hvb.2) (hshort v b' hv hb' hvb'₀ hvb'.2)
    (hcut a' v b ha' hv hb (ha'u₀.trans huv) hvb₀ x' y hx' hy hmix)
    (hcut a' v b' ha' hv hb' (ha'u₀.trans huv) hvb'₀ x' y' hx' hy' hxy')
  have hf : 4 * (R + 2) + (R + 2) ^ 2 = spatialFactor D := by unfold R spatialFactor; ring
  rw [hf] at hh₁ hh₂
  have hMV : 1 ≤ M ^ 2 * V ^ 2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hM) (one_le_pow₀ hV)
  have he' : e ≤ M ^ 2 * V ^ 2 * e := le_mul_of_one_le_left he.le hMV
  have htri := abs_sub_le (W.landscape η a b x y ω) (W.landscape η a' b x' y ω)
    (W.landscape η a' b' x' y' ω)
  nlinarith only [htri, hh₁, hh₂, he']

public theorem small_modulus_good (W : KernelScale Cw) {J : Finset ℝ}
    {M D V α δ ρ τ s s' t t' u v : ℝ} {ω : W.Ω}
    (hT : 1 ≤ W.T) (hM : 1 ≤ M) (hD : 1 ≤ D) (hV : 1 ≤ V)
    (hα : α ≤ 1) (hδ : 0 ≤ δ) (hδ' : 3 * δ / 4 ≤ 1) (hq : δ / 4 ≤ 1 / 3)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hmesh : 8 * W.T⁻¹ ≤ 1)
    (hmesh' : 16 * W.T⁻¹ ≤ τ) (hτ : 2 * τ = ρ) (herr : W.T⁻¹ ≤ ρ ^ (δ / 4))
    (hs : s ∈ J) (hs' : s' ∈ J) (ht : t ∈ J) (ht' : t' ∈ J) (hu : u ∈ J) (hv : v ∈ J)
    (huv : u < v)
    (hau : ∀ a ∈ ({s, s'} : Finset ℝ), ρ ^ (1 / 3 : ℝ) ≤ u - a ∧ u - a ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (hvb : ∀ b ∈ ({t, t'} : Finset ℝ), ρ ^ (1 / 3 : ℝ) ≤ b - v ∧ b - v ≤ 2 * ρ ^ (1 / 3 : ℝ))
    (hab : |s - s'| + |t - t'| ≤ ρ)
    (hD' : ∀ a b : ℝ, a ∈ J → b ∈ J → b - a ≤ D)
    (hspacing : ∀ a b : ℝ, a ∈ J → b ∈ J → a < b → W.T * a + 2 ≤ W.T * b)
    (hG : ∀ a b : ℝ, a ∈ J → b ∈ J → a < b →
      weightedGain α (fun x y => W.gain η a b x y ω) ≤ ENNReal.ofReal (V * (b - a) ^ (3 * δ / 4)))
    (hE : ∀ a c b : ℝ, a ∈ J → c ∈ J → b ∈ J → a < c → c < b →
      ∀ x y : Plane, ‖x‖ < M + 1 → ‖y‖ < M + 1 → OnGrid W.T (M + 1) x y →
        |W.landscape η a b x y ω - cutMaximum W η a c b x y ω| ≤ ρ ^ (δ / 4)) :
    kernelModulus M τ (fun x y => W.landscape η s t x y ω)
      (fun x y => W.landscape η s' t' x y ω) ≤
      ENNReal.ofReal (modulusFactor D * M ^ 2 * V ^ 2 * ρ ^ (δ / 4)) := by
  classical
  have ht₀ := zero_lt_one.trans_le hT
  let B := (2 * spatialFactor D + 4) * (M + 1) ^ 2 * V ^ 2 * ρ ^ (δ / 4)
  obtain ⟨hd₁, hd₂⟩ := time_pair_distance hab
  have haJ (a : ℝ) (h : a ∈ ({s, s'} : Finset ℝ)) : a ∈ J := by
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hs
    · rwa [Finset.mem_singleton.1 h]
  have hbJ (b : ℝ) (h : b ∈ ({t, t'} : Finset ℝ)) : b ∈ J := by
    rcases Finset.mem_insert.1 h with rfl | h
    · exact ht
    · rwa [Finset.mem_singleton.1 h]
  have hcmp (a a' b b' : ℝ)
      (ha : a ∈ ({s, s'} : Finset ℝ)) (ha' : a' ∈ ({s, s'} : Finset ℝ))
      (hb : b ∈ ({t, t'} : Finset ℝ)) (hb' : b' ∈ ({t, t'} : Finset ℝ))
      (x y x' y' : Plane) (hx : ‖x‖ < M + 1) (hy : ‖y‖ < M + 1)
      (hx' : ‖x'‖ < M + 1) (hy' : ‖y'‖ < M + 1)
      (hxy : OnGrid W.T (M + 1) x y) (hxy' : OnGrid W.T (M + 1) x' y')
      (hd : ‖x - x'‖ + ‖y - y'‖ ≤ ρ) :
      |W.landscape η a b x y ω - W.landscape η a' b' x' y' ω| ≤ B :=
    grid_compare W ht₀ (by linarith) hD hV hα hδ hδ' hq hρ hρ' hu hv huv hD' hspacing hG hE
      (haJ a ha) (haJ a' ha') (hbJ b hb) (hbJ b' hb') (hau a ha) (hau a' ha')
      (hvb b hb) (hvb b' hb') (hd₁ a ha a' ha') (hd₂ b hb b' hb') hx hy hx' hy' hxy hxy' hd
  have h1 : s ∈ ({s, s'} : Finset ℝ) := Finset.mem_insert_self _ _
  have h2 : s' ∈ ({s, s'} : Finset ℝ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h3 : t ∈ ({t, t'} : Finset ℝ) := Finset.mem_insert_self _ _
  have h4 : t' ∈ ({t, t'} : Finset ℝ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have htime (a b : ℝ) (ha : a ∈ ({s, s'} : Finset ℝ)) (hb : b ∈ ({t, t'} : Finset ℝ)) :
      a < b :=
    (sub_pos.1 ((Real.rpow_pos_of_pos hρ _).trans_le (hau a ha).1)).trans
      (huv.trans (sub_pos.1 ((Real.rpow_pos_of_pos hρ _).trans_le (hvb b hb).1)))
  have hf := coordinate_semiconvex W η ht₀ (hspacing s t hs ht (htime s t h1 h3)) ω
  have hg := coordinate_semiconvex W η ht₀ (hspacing s' t' hs' ht' (htime s' t' h2 h4)) ω
  apply modulus_le
  intro x y x' y' hx hy hx' hy' hd
  have hh := grid_interpolation (M := M) (B := B)
    (f := fun z => W.landscape η s t z.1 z.2 ω) (g := fun z => W.landscape η s' t' z.1 z.2 ω)
    hT hmesh (by linarith : 16 * W.T⁻¹ ≤ ρ)
    hf hg (hcmp s s t t h1 h1 h3 h3) (hcmp s' s' t' t' h2 h2 h4 h4)
    (fun x y x' y' hx hy hx' hy' hxy hxy' hh => hcmp s s' t t' h1 h2 h3 h4 x y x' y'
      hx hy hx' hy' hxy hxy' (by linarith)) hx hy hx' hy' (by linarith)
  refine hh.trans ?_
  have hM2 : (M + 1) ^ 2 ≤ 4 * M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 1)]
  have hsF : 0 ≤ 2 * spatialFactor D + 4 := by unfold spatialFactor; positivity
  have hV2 : 1 ≤ M ^ 2 * V ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) (one_le_pow₀ hV)
  have hlim : W.T⁻¹ ≤ M ^ 2 * V ^ 2 * ρ ^ (δ / 4) :=
    herr.trans (le_mul_of_one_le_left (Real.rpow_nonneg hρ.le _) hV2)
  have hB : B ≤ (2 * spatialFactor D + 4) * (4 * M ^ 2) * V ^ 2 * ρ ^ (δ / 4) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hsF) (sq_nonneg _))
      (Real.rpow_nonneg hρ.le _)
  unfold modulusFactor
  nlinarith only [hB, hlim]

end KPZ.KernelEstimates
