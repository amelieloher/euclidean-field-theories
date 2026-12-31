module

public import YMFlow.M456.Proofs.QuadTransfer.Phi

/-!
# l.quadtransfer: the gradient of `Φ_R`

For symmetric `𝔪`, `R_c Φ_R = Σ_{x,y} 𝔪(x,y) (R_c c_x) c_y` (`vD_Phi`); the derivatives of the `c_x` are
bounded and vanish off the internal links of `Y_R`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- Exchanging the two pairs of a fourfold sum over the internal links and the basis. -/
theorem sum_swap_pairs (E : Finset (Link ℤ)) (G : Link ℤ → LieIdx N → Link ℤ → LieIdx N → ℝ) :
    ∑ e ∈ E, ∑ a, ∑ f ∈ E, ∑ b, G e a f b = ∑ e ∈ E, ∑ a, ∑ f ∈ E, ∑ b, G f b e a := by
  symm
  calc ∑ e ∈ E, ∑ a, ∑ f ∈ E, ∑ b, G f b e a = ∑ e ∈ E, ∑ f ∈ E, ∑ a, ∑ b, G f b e a :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ f ∈ E, ∑ e ∈ E, ∑ a, ∑ b, G f b e a := Finset.sum_comm
    _ = ∑ f ∈ E, ∑ e ∈ E, ∑ b, ∑ a, G f b e a :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ f ∈ E, ∑ b, ∑ e ∈ E, ∑ a, G f b e a := Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-- **The gradient of `Φ_R`.** -/
theorem vD_Phi {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm)
    (c : HS.VecIdx (Link (Torus L)) N) (U : Field (Torus L) (SU N)) :
    vD (Phi L R m) c U = ∑ e ∈ boxLinks R, ∑ a, ∑ f ∈ boxLinks R, ∑ b,
      m (e, a) (f, b) * vD (cfun L R (e, a)) c U * cfun L R (f, b) U := by
  have hs : ∀ x : Link ℤ × LieIdx N, x.1 ∈ boxLinks R → HS.IsSmooth (cfun (N := N) L R x) :=
    fun x hx => isSmooth_cfun hL (mem_boxLinks.1 hx)
  have hterm : ∀ e ∈ boxLinks R, ∀ a, ∀ f ∈ boxLinks R, ∀ b,
      HS.IsSmooth (fun V => m (e, a) (f, b) * cfun L R (e, a) V * cfun L R (f, b) V) :=
    fun e he a f hf b => isSmooth_mul (isSmooth_mul (isSmooth_const _) (hs (e, a) he)) (hs (f, b) hf)
  unfold vD Phi
  rw [vDeriv_const_mul (isSmooth_sum _ fun e he => isSmooth_sum _ fun a _ =>
    isSmooth_sum _ fun f hf => isSmooth_sum _ fun b _ => hterm e he a f hf b)]
  rw [vDeriv_sum _ fun e he => isSmooth_sum _ fun a _ => isSmooth_sum _ fun f hf =>
    isSmooth_sum _ fun b _ => hterm e he a f hf b]
  have h1 : ∀ e ∈ boxLinks R, HS.vDeriv (fun V => ∑ a, ∑ f ∈ boxLinks R, ∑ b,
      m (e, a) (f, b) * cfun L R (e, a) V * cfun L R (f, b) V) U (HS.basisAt c) =
      ∑ a, ∑ f ∈ boxLinks R, ∑ b, (m (e, a) (f, b) * vD (cfun L R (e, a)) c U * cfun L R (f, b) U +
        m (e, a) (f, b) * cfun L R (e, a) U * vD (cfun L R (f, b)) c U) := by
    intro e he
    rw [vDeriv_sum _ fun a _ => isSmooth_sum _ fun f hf => isSmooth_sum _ fun b _ => hterm e he a f hf b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vDeriv_sum _ fun f hf => isSmooth_sum _ fun b _ => hterm e he a f hf b]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [vDeriv_sum _ fun b _ => hterm e he a f hf b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [vDeriv_mul (isSmooth_mul (isSmooth_const _) (hs (e, a) he)) (hs (f, b) hf),
      vDeriv_const_mul (hs (e, a) he)]
    rfl
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib]
  rw [sum_swap_pairs (boxLinks R) (fun e a f b =>
    m (e, a) (f, b) * cfun L R (e, a) U * vD (cfun L R (f, b)) c U)]
  have h2 : ∑ e ∈ boxLinks R, ∑ a, ∑ f ∈ boxLinks R, ∑ b,
      m (f, b) (e, a) * cfun L R (f, b) U * vD (cfun L R (e, a)) c U =
      ∑ e ∈ boxLinks R, ∑ a, ∑ f ∈ boxLinks R, ∑ b,
      m (e, a) (f, b) * vD (cfun L R (e, a)) c U * cfun L R (f, b) U :=
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun b _ => by rw [hm (f, b) (e, a)]; ring
  rw [h2]
  unfold vD
  ring

/-- The derivatives of `c_x` vanish off the internal links of `Y_R`. -/
theorem vD_cfun_eq_zero {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    {c : HS.VecIdx (Link (Torus L)) N} (hc : c.1 ∉ boxT L R) (U : Field (Torus L) (SU N)) :
    vD (cfun L R x) c U = 0 := by
  have : cfun (N := N) L R x = wsf (cW L x) := funext (cfun_eq hL hx)
  rw [this]
  exact vD_wsf_eq_zero (wsIn_cW hx) hc U

/-- `Σ_c |R_c c_x| ≤ C_1(R)`. -/
theorem sum_abs_vD_cfun_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (U : Field (Torus L) (SU N)) :
    ∑ c, |vD (cfun L R x) c U| ≤ cK0 N * (cU N * (2 * (boxLinks R).card + 4 : ℕ)) * (4 * R * ((1 / (N : ℝ)) * cB N)) := by
  have : cfun (N := N) L R x = wsf (cW L x) := funext (cfun_eq hL hx)
  rw [this]
  refine (sum_abs_vD_wsf_le (nlkLe_cW hx) U).trans ?_
  exact mul_le_mul_of_nonneg_left (mass_cW_le hx)
    (mul_nonneg (cK0_nonneg N) (mul_nonneg (cU_nonneg N) (Nat.cast_nonneg _)))

/-- `|c_x| ≤ C_0(R)`. -/
theorem abs_cfun_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (U : Field (Torus L) (SU N)) : |cfun L R x U| ≤ cK0 N * (4 * R * ((1 / (N : ℝ)) * cB N)) := by
  rw [cfun_eq hL hx]
  exact (abs_wsf_le _ _).trans (mul_le_mul_of_nonneg_left (mass_cW_le hx) (cK0_nonneg N))

end YMFlow.M456.Proofs.QuadTransfer
