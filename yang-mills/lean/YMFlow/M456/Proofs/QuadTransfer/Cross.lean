module

public import YMFlow.M456.Proofs.QuadTransfer.Mixed

/-!
# l.quadtransfer: the cross term, pointwise identities

`F̃ = ½ Σ_a F_{p,u_a}²` (`ftil`). With `ζ_a = Z_p·u_a` and `S_y = Σ_s ε_s ζ_{p_s,b}` (`α^{1/2}c_y`):
`α⟨∂F̃, ∂Φ_R⟩ = Σ_a Σ_{x,y} 𝔪(x,y) ζ_a S_y Γ'(a,x)` (`cross_eq`), and on the Gaussian side
`⟨𝔣A, 𝔮A⟩ = Σ_a Σ_{x,y} 𝔪(x,y) Γ'₀(a,x) γ_a (𝒲₀A)_y` (`vecInner_cross_eq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks)

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- `F̃ = ½ Σ_a F_{p,u_a}²`. -/
def ftil (L : ℕ+) (R : ℕ) (p : Plaq ℤ) (U : Field (Torus L) (SU N)) : ℝ :=
  (1 / 2) * ∑ a, Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a) U *
    Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a) U

theorem isSmooth_ftil {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p) :
    HS.IsSmooth (ftil (N := N) L R p) :=
  isSmooth_mul (isSmooth_const _) (isSmooth_sum _ fun _ _ =>
    isSmooth_mul (isSmooth_fpxi hL hp _) (isSmooth_fpxi hL hp _))

theorem vD_ftil {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    (c : HS.VecIdx (Link (Torus L)) N) (U : Field (Torus L) (SU N)) :
    vD (ftil L R p) c U = ∑ a, Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a) U *
      vD (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a)) c U := by
  have hs := fun a => isSmooth_fpxi (N := N) hL hp (lieBasis N a)
  unfold vD ftil
  rw [vDeriv_const_mul (isSmooth_sum _ fun a _ => isSmooth_mul (hs a) (hs a)),
    vDeriv_sum _ fun a _ => isSmooth_mul (hs a) (hs a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vDeriv_mul (hs a) (hs a)]
  ring

/-- Moving the frame sum inside four sums. -/
theorem sum_comm_frame {ι : Type} [Fintype ι] (E : Finset (Link ℤ))
    (T : ι → LieIdx N → Link ℤ → LieIdx N → Link ℤ → LieIdx N → ℝ) :
    ∑ c, ∑ a, ∑ e ∈ E, ∑ a1, ∑ f ∈ E, ∑ b, T c a e a1 f b =
      ∑ a, ∑ e ∈ E, ∑ a1, ∑ f ∈ E, ∑ b, ∑ c, T c a e a1 f b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]

/-- **The cross term, pointwise.** -/
theorem cross_eq {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    {m : LMat N} (hm : m.IsSymm) {α : ℝ} (hα : 0 ≤ α) (U : Field (Torus L) (SU N)) :
    α * ∑ c, vD (ftil L R p) c U * vD (Phi L R m) c U =
      ∑ a, ∑ e ∈ boxLinks R, ∑ a1, ∑ f ∈ boxLinks R, ∑ b, m (e, a1) (f, b) *
        (zv α R p a U * ((stepsOf f).map fun s => (s.2 : ℝ) * zv α R s.1 b U).sum) * mgram L R p a (e, a1) U := by
  have hz : ∀ a (f : Link ℤ) b, α * Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a) U * cfun L R (f, b) U =
      zv α R p a U * ((stepsOf f).map fun s => (s.2 : ℝ) * zv α R s.1 b U).sum := by
    intro a f b
    have h : Real.sqrt α * cfun L R (f, b) U =
        ((stepsOf f).map fun s => (s.2 : ℝ) * zv α R s.1 b U).sum := sqrt_mul_cfun α R (f, b) U
    rw [← h, zv_eq]
    have h2 := Real.mul_self_sqrt hα
    linear_combination (-(Fpxi (0 : Pt (Torus L)) R (plaqAt 0 p) (lieBasis N a) U * cfun L R (f, b) U)) * h2
  simp_rw [vD_ftil hL hp, vD_Phi hL hm, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_frame]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a1 _ =>
    Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← hz a f b, mgram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- `Γ'₀(a,(e,a₁)) = δ_{a a₁} Σ_{e'} f_p(e') w(e,e')`. -/
theorem mgram0_eq (hT : Sixth.TreeClaims N) (R : ℕ) (p : Plaq ℤ) (a : LieIdx N) (e : Link ℤ) (a1 : LieIdx N) :
    mgram0 R p a (e, a1) = (if a1 = a then 1 else 0) * ∑ e' ∈ boxLinks R, curlTest p e' * W0Kern e e' := by
  rw [mgram0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [wco_eq hT]
  dsimp only
  rw [Fintype.sum_eq_single (f := fun a' : LieIdx N => curlTest p e' * (if a' = a then 1 else 0) *
    (W0Kern e e' * (if a' = a1 then 1 else 0))) a1 (fun b hb => by simp [hb])]
  by_cases h1 : a1 = a <;> simp [h1]

/-- **The Gaussian cross term, pointwise.** -/
theorem vecInner_cross_eq (hT : Sixth.TreeClaims N) {R : ℕ} {p : Plaq ℤ} (hp : PlaqWithin (InCube 0 R) p)
    {m : LMat N} (hm : m.SupportedIn R) (A : Field ℤ (Lie N)) :
    vecInner (lmatApply (flatHess p) A) (lmatApply (W0conj m) A) =
      ∑ a, ∑ e ∈ boxLinks R, ∑ a1, ∑ f ∈ boxLinks R, ∑ b, m (e, a1) (f, b) *
        (gv p a A * gw R f b A) * mgram0 R p a (e, a1) := by
  have hr : ∀ a, ∀ e ∈ boxLinks R, ∑ a1, ∑ f ∈ boxLinks R, ∑ b, m (e, a1) (f, b) * (gv p a A * gw R f b A) *
      mgram0 R p a (e, a1) = ∑ f ∈ boxLinks R, ∑ b, m (e, a) (f, b) * (gv p a A * gw R f b A) *
        ∑ e' ∈ boxLinks R, curlTest p e' * W0Kern e e' := by
    intro a e _
    simp only [mgram0_eq hT]
    rw [Fintype.sum_eq_single (f := fun a1 : LieIdx N => ∑ f ∈ boxLinks R, ∑ b, m (e, a1) (f, b) *
      (gv p a A * gw R f b A) * ((if a1 = a then 1 else 0) * ∑ e' ∈ boxLinks R, curlTest p e' * W0Kern e e'))
      a (fun b hb => by simp [hb])]
    simp
  have perm : ∀ T : Link ℤ → Link ℤ → Link ℤ → LieIdx N → ℝ,
      ∑ x ∈ boxLinks R, ∑ e ∈ boxLinks R, ∑ f ∈ boxLinks R, ∑ b, T x e f b =
        ∑ e ∈ boxLinks R, ∑ f ∈ boxLinks R, ∑ b, ∑ x ∈ boxLinks R, T x e f b := fun T => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
  rw [vecInner_flat hp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (hr a)]
  simp only [lmatApply_q hT hm, Finset.mul_sum]
  rw [perm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e' _ => ?_
  ring

end YMFlow.M456.Proofs.QuadTransfer
