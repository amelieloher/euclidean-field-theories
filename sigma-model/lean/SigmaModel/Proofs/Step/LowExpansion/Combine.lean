module

public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Combine the four deterministic smooth bounds (L2038–L2061). -/

public section

namespace SigmaModel.LowExpansionAux

theorem combine_at {n m : ℕ} (X : StepData) (Y : Lattice)
    (E : Finset (EdgeOf Lattice)) (W : Fin 2 → Config Lattice n → ℝ)
    (F Fc : ℕ → Config Lattice n → ℝ) (a b K : ℝ)
    (he : 0 ≤ X.eps) (he1 : X.eps ≤ 1) (hbig : 1 ≤ X.big)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (ht : Periods.plane.SmoothLe 8 X.u' Y E
      (fun V => W 0 V+W 1 V-Fc 8 V) (a*X.eps^6*X.big^m))
    (hw : Periods.plane.SmoothLe 8 X.u' Y E (W 1) (a*X.eps^4*X.big^m))
    (hc : Periods.plane.SmoothLe 8 X.u' Y E
      (fun V => F 8 V-Fc 8 V) (b*X.eps^6*X.big^m))
    (hf : Periods.plane.SmoothLe 8 X.u' Y E (F 6) (K*X.eps^2*X.big^m))
    (hd : Periods.plane.SmoothLe 8 X.u' Y E
      (fun V => F 8 V-F 6 V) (K*X.eps^4*X.big^m)) :
    LowTaylorJets X Y E W F (4*(a+b+K)*X.eps^6*X.big^m)
      (4*(a+b+K)*X.eps^4*X.big^m) ∧
    LowFactorSizes X Y E W (4*(a+b+K)*X.eps^2*X.big^m)
      (4*(a+b+K)*X.eps^4*X.big^m) := by
  have h6 := smoothLe_sub ht hc
  have e6 : (fun V => W 0 V+W 1 V-Fc 8 V-(F 8 V-Fc 8 V)) =
      fun V => W 0 V+W 1 V-F 8 V := by funext V; ring
  rw [e6] at h6
  have h4 := smoothLe_sub (smoothLe_add h6 hd) hw
  have e4 : (fun V => W 0 V+W 1 V-F 8 V+(F 8 V-F 6 V)-W 1 V) =
      fun V => W 0 V-F 6 V := by funext V; ring
  rw [e4] at h4
  have h2 := smoothLe_add h4 hf
  have e2 : (fun V => W 0 V-F 6 V+F 6 V) = W 0 := by
    funext V
    ring
  rw [e2] at h2
  have p64 : X.eps^6 ≤ X.eps^4 := pow_le_pow_of_le_one he he1 (by decide)
  have p42 : X.eps^4 ≤ X.eps^2 := pow_le_pow_of_le_one he he1 (by decide)
  have hM : 0 ≤ X.big^m := pow_nonneg (zero_le_one.trans hbig) _
  have hmul (c : ℝ) (hc : 0 ≤ c) {i j : ℕ} (hij : X.eps^i ≤ X.eps^j) :
      c*X.eps^i*X.big^m ≤ c*X.eps^j*X.big^m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hij hc) hM
  have hK0 := zero_le_one.trans hK
  have h46 := hmul a ha p64
  have h46' := hmul b hb p64
  have h24 := hmul a ha p42
  have h24' := hmul b hb p42
  have h24'' := hmul K hK0 p42
  have hp (i : ℕ) : 0 ≤ X.eps^i*X.big^m := mul_nonneg (pow_nonneg he _) hM
  refine ⟨⟨smoothLe_mono_real h6 ?_,smoothLe_mono_real h4 ?_⟩,
    ⟨smoothLe_mono_real h2 ?_,smoothLe_mono_real hw ?_⟩⟩
  · nlinarith only [mul_nonneg ha (hp 6),mul_nonneg hb (hp 6),mul_nonneg hK0 (hp 6)]
  · nlinarith only [h46,h46',mul_nonneg ha (hp 4),mul_nonneg hb (hp 4),
      mul_nonneg hK0 (hp 4)]
  · nlinarith only [h46,h46',h24,h24',h24'',mul_nonneg ha (hp 2),
      mul_nonneg hb (hp 2),mul_nonneg hK0 (hp 2)]
  · nlinarith only [mul_nonneg ha (hp 4),mul_nonneg hb (hp 4),mul_nonneg hK0 (hp 4)]

end SigmaModel.LowExpansionAux
