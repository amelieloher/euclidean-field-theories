module

public import YMFlow.M456.Proofs.QuadTransfer.PhiDeriv
public import YMFlow.M456.Proofs.QuadTransfer.Gauge
public import YMFlow.M456.Proofs.QuadTransfer.Lp
import YMFlow.Lib.LatticeSym.XR1
import YMFlow.Lib.Misc.XR1
import YMFlow.Lib.SUChart.XR1

/-!
# l.quadtransfer: the derivatives of `c_x` at the rooted field

`c_x = Σ_s ε_s F_{p_s,u_b}` (`cfun_eq_sum`), so `R_{(e',a)} c_x(U^♮) = Σ_s ε_s ⟨∂_{e'}F_{p_s,u_b}(U^♮), u_a⟩`, which
(e.rootderivative) compares with `w_x(e') δ_{ab}`, `w_x(e') = Σ_s ε_s f_{p_s}(e')` (`abs_vD_cfun_sub_le`,
`lpLe_errD`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- The steps of the link `e`. -/
abbrev stepsOf (e : Link ℤ) : List (Plaq ℤ × ℤ) := rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2

section ListSums

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isSmooth_list_sum {β : Type} (l : List β) (c : β → ℝ) (F : β → (ι → SU N) → ℝ)
    (hF : ∀ b ∈ l, HS.IsSmooth (F b)) : HS.IsSmooth (fun V => (l.map fun b => c b * F b V).sum) := by
  induction l with
  | nil => simpa using isSmooth_const (ι := ι) (N := N) 0
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact isSmooth_add (isSmooth_mul (isSmooth_const _) (hF b List.mem_cons_self))
      (ih fun b' hb' => hF b' (List.mem_cons_of_mem _ hb'))

theorem vD_list_sum {β : Type} (l : List β) (c : β → ℝ) (F : β → (ι → SU N) → ℝ)
    (hF : ∀ b ∈ l, HS.IsSmooth (F b)) (a : HS.VecIdx ι N) (U : ι → SU N) :
    vD (fun V => (l.map fun b => c b * F b V).sum) a U = (l.map fun b => c b * vD (F b) a U).sum := by
  induction l with
  | nil => simpa [vD] using vDeriv_const (0 : ℝ) U (HS.basisAt a)
  | cons b l ih =>
    have hb := hF b List.mem_cons_self
    have hl : ∀ b' ∈ l, HS.IsSmooth (F b') := fun b' hb' => hF b' (List.mem_cons_of_mem _ hb')
    simp only [List.map_cons, List.sum_cons]
    unfold vD at ih ⊢
    rw [vDeriv_add (isSmooth_mul (isSmooth_const _) hb) (isSmooth_list_sum l c F hl),
      vDeriv_const_mul hb, ih hl]

end ListSums

theorem abs_list_sum_le {β : Type} (l : List β) (f : β → ℝ) : |(l.map f).sum| ≤ (l.map fun b => |f b|).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem list_sum_le_length_mul {β : Type} (l : List β) (f : β → ℝ) {B : ℝ} (h : ∀ b ∈ l, f b ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    have := h b List.mem_cons_self
    linarith

/-- **`c_x` as a combination of the `F_{p_s, u_b}`.** -/
theorem cfun_eq_sum (L : ℕ+) (R : ℕ) (x : Link ℤ × LieIdx N) :
    cfun (N := N) L R x = fun U => ((stepsOf x.1).map fun s =>
      (s.2 : ℝ) * Fpxi (0 : Pt (Torus L)) R (plaqAt 0 s.1) (lieBasis N x.2) U).sum := by
  funext U
  rw [cfun, cvec, Lib.SUChart.inner_list_sum]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [real_inner_smul_left]
  rfl

theorem isSmooth_fpxi {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {Q : Plaq ℤ} (hQ : PlaqWithin (InCube 0 R) Q)
    (ξ : Lie N) : HS.IsSmooth (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 Q) ξ) := by
  have : Fpxi (0 : Pt (Torus L)) R (plaqAt 0 Q) ξ = wsf (fqW L Q ξ) := funext (fpxi_eq hL hQ ξ)
  rw [this]
  exact isSmooth_wsf _

/-- The derivative of `c_x` through the gradients of the `F_{p_s, u_b}`. -/
theorem vD_cfun_eq {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (c : HS.VecIdx (Link (Torus L)) N) (V : Field (Torus L) (SU N)) :
    vD (cfun L R x) c V = ((stepsOf x.1).map fun s => (s.2 : ℝ) *
      inner ℝ (lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 s.1) (lieBasis N x.2)) V c.1) (lieBasis N c.2)).sum := by
  have hs : ∀ s ∈ stepsOf x.1, HS.IsSmooth (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 s.1) (lieBasis N x.2)) :=
    fun s hs => isSmooth_fpxi hL (plaqWithin_of_mem hx hs) _
  rw [cfun_eq_sum, vD_list_sum _ _ _ hs]
  congr 1
  refine List.map_congr_left fun s hsm => ?_
  rw [vD_eq_inner_lieGrad (hs s hsm)]

/-- The coefficient `w_x(e') = Σ_s ε_s f_{p_s}(e')`. -/
def wco (x : Link ℤ × LieIdx N) (e' : Link ℤ) : ℝ := ((stepsOf x.1).map fun s => (s.2 : ℝ) * curlTest s.1 e').sum

/-- The error of (e.rootderivative) summed over the steps of `x`. -/
def errD (L : ℕ+) (R : ℕ) (x : Link ℤ × LieIdx N) (e' : Link ℤ) (U : Field (Torus L) (SU N)) : ℝ :=
  ((stepsOf x.1).map fun s => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 s.1) (lieBasis N x.2))
    (rootedField 0 R U) (linkAt 0 e') - curlTest s.1 e' • lieBasis N x.2‖).sum

theorem errD_nonneg (L : ℕ+) (R : ℕ) (x : Link ℤ × LieIdx N) (e' : Link ℤ) (U : Field (Torus L) (SU N)) :
    0 ≤ errD L R x e' U :=
  List.sum_nonneg fun _ h => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
    exact norm_nonneg _

theorem inner_basis (a b : LieIdx N) : inner ℝ (lieBasis N b) (lieBasis N a) = if a = b then 1 else 0 := by
  rw [orthonormal_iff_ite.1 (lieBasis N).orthonormal b a]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The derivative of `c_x` at the rooted field against `w_x`.** -/
theorem abs_vD_cfun_sub_le {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Link ℤ × LieIdx N} (hx : InBox R x.1)
    (e' : Link ℤ) (a : LieIdx N) (U : Field (Torus L) (SU N)) :
    |vD (cfun L R x) (linkAt 0 e', a) (rootedField 0 R U) - wco x e' * (if a = x.2 then 1 else 0)| ≤
      errD L R x e' U := by
  rw [vD_cfun_eq hL hx, wco]
  have hw : ((stepsOf x.1).map fun s => (s.2 : ℝ) * curlTest s.1 e').sum * (if a = x.2 then 1 else 0) =
      ((stepsOf x.1).map fun s => (s.2 : ℝ) *
        inner ℝ (curlTest s.1 e' • lieBasis N x.2) (lieBasis N a)).sum := by
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
    rw [real_inner_smul_left, inner_basis]
    ring
  rw [hw, Lib.Misc.list_sum_sub]
  refine (abs_list_sum_le _ _).trans (le_of_eq_of_le rfl ?_)
  unfold errD
  refine List.sum_le_sum fun s hs => ?_
  rw [← mul_sub, ← inner_sub_left, abs_mul]
  rcases rootSteps_sign _ _ _ s hs with h | h <;>
  · rw [h]
    simp only [Int.cast_one, Int.cast_neg, abs_neg, abs_one, one_mul]
    refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [(lieBasis N).orthonormal.1 a, mul_one]

/-- **(e.rootderivative) summed over the steps.** -/
theorem lpLe_errD {L : ℕ+} {R : ℕ} {μ : Measure (Field (Torus L) (SU N))} {b : ℝ} (hb : 0 ≤ b)
    {x : Link ℤ × LieIdx N} (hx : InBox R x.1) {e' : Link ℤ} (he' : InBox R e')
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 q) (lieBasis N a)) (rootedField 0 R U)
        (linkAt 0 e') - curlTest q e' • lieBasis N a‖) b) :
    LpLe μ 3 (errD L R x e') (4 * R * b) := by
  have h : ∀ l : List (Plaq ℤ × ℤ), (∀ s ∈ l, PlaqWithin (InCube 0 R) s.1) →
      LpLe μ 3 (fun U => (l.map fun s => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 s.1) (lieBasis N x.2))
        (rootedField 0 R U) (linkAt 0 e') - curlTest s.1 e' • lieBasis N x.2‖).sum) (l.length * b) := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
      exact ⟨aestronglyMeasurable_const, by simp⟩
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hRD e' s.1 x.2 he' (hl s List.mem_cons_self)
      have h2 := ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
      have := LpLe.add (by norm_num) h1 h2 hb (by positivity)
      refine LpLe.mono_bound this (le_of_eq ?_)
      ring
  have hlen : ((stepsOf x.1).length : ℝ) ≤ 4 * R := by
    exact_mod_cast (Lib.LatticeSym.length_rootSteps_le _ _ _).trans (Lib.LatticeSym.sum_natAbs_le hx)
  exact LpLe.mono_bound (h _ fun s hs => plaqWithin_of_mem hx hs) (by gcongr)

end YMFlow.M456.Proofs.QuadTransfer
