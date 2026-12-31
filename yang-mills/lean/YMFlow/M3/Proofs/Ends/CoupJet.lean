module

public import YMFlow.M3.Proofs.Ends.Chain
public import YMFlow.M3.Proofs.Ends.Coupling

/-!
# l.ends, helper: the blocks of the vertices of the coupling at `ϑ = 0` (B:576-600)

In the transport coordinates the coupling of one coarse link is `G(u) = h(Lu, β(u))`: `L` reads the coarse coordinate, `β` is the coordinate of
`Q` of the fine field. A direction `r` is *retained* if `Lr = β'(0)r` (the image of `Ξ_f`), and `g` is *gapped* if `β` does not depend on it
(the coarse coordinate at a fixed fine field). At `u = 0`:

- `G'''[r₁,r₂,r₃] = 0`, `G'''[g,r₁,r₂] = -⟨Lg, β''[r₁,r₂]⟩`, `G'''[g,g',r] = 0`;
- `G''''[r₁,r₂,r₃,r₄] = Σ ⟨β''[r_i,r_j], β''[r_k,r_l]⟩` over the three pairings: exactly the term which the integration of the coarse
  coordinate subtracts (the Schur complement);
- `Σ_β G''''[r,r',g_β,g_β] = -2 D²(-log J)[Lr,Lr']` for `g_β` with `Lg_β = e_β` (`gap_haar`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open Filter Topology YMFlow

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coupling in the coordinates `(Lu, β(u))`. -/
@[expose] def cG (L : E →L[ℝ] Lie N) (β : E → Lie N) (u : E) : ℝ := hq (L u, β u)

/-- A retained direction. -/
@[expose] def Ret (L : E →L[ℝ] Lie N) (β : E → Lie N) (r : E) : Prop := dd r β 0 = L r

/-- A gapped direction. -/
@[expose] def Gap (β : E → Lie N) (g : E) : Prop := ∀ᶠ u in 𝓝 (0 : E), dd g β u = 0

variable {L : E →L[ℝ] Lie N} {β : E → Lie N}

private theorem smP (hβ : ContDiffAt ℝ 4 β 0) : ContDiffAt ℝ 4 (fun u => (L u, β u)) 0 :=
  L.contDiff.contDiffAt.prodMk hβ

/-- The derivative of a pair with a constant first component. -/
private theorem dd_mk {f : E → Lie N} {v : E → Lie N} {a : E} {x : E} (hv : HasFDerivAt v (0 : E →L[ℝ] Lie N) x)
    (hf : DifferentiableAt ℝ f x) : dd a (fun u => (v u, f u)) x = (0, dd a f x) := by
  unfold dd; rw [(hv.prodMk hf.hasFDerivAt).fderiv]; rfl

section Derivs

variable (hβ : ContDiffAt ℝ 4 β 0)
include hβ

private theorem p1 (a : E) : dd a (fun u => (L u, β u)) =ᶠ[𝓝 0] fun u => (L a, dd a β u) := by
  filter_upwards [ev_smooth (n := 4) hβ] with u hu
  unfold dd
  rw [(L.hasFDerivAt.prodMk (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv]; rfl

private theorem p2 (a b : E) : dd b (dd a (fun u => (L u, β u))) =ᶠ[𝓝 0] fun u => ((0 : Lie N), dd b (dd a β) u) := by
  refine (dd_congr (p1 hβ a) b).trans ?_
  filter_upwards [ev_smooth (n := 3) (contDiffAt_dd (m := 3) (n := 4) hβ (by norm_num) a)] with u hu
  exact dd_mk (hasFDerivAt_const _ u) (hu.differentiableAt (by norm_num))

private theorem p3 (a b c : E) : dd c (dd b (dd a (fun u => (L u, β u)))) 0 = ((0 : Lie N), dd c (dd b (dd a β)) 0) := by
  rw [(dd_congr (p2 hβ a b) c).self_of_nhds]
  exact dd_mk (hasFDerivAt_const _ _) ((contDiffAt_dd (m := 2) (n := 3) (contDiffAt_dd (m := 3) (n := 4) hβ (by norm_num) a)
    (by norm_num) b).differentiableAt (by norm_num))

end Derivs

private theorem hq4 : ContDiffAt ℝ 4 (hq (N := N)) 0 := contDiff_hq.contDiffAt

section Jets

variable (hβ : ContDiffAt ℝ 4 β 0) (h0 : β 0 = 0)
include hβ h0

omit hβ in
private theorem pz : (fun u => (L u, β u)) 0 = (0 : Lie N × Lie N) := by
  show (L 0, β 0) = 0
  rw [map_zero, h0]; rfl

/-- The third derivative of the coupling. -/
theorem cG_three (a b c : E) : dd c (dd b (dd a (cG L β))) 0 =
    -(inner ℝ (dd c (dd b β) 0) (L a - dd a β 0) + inner ℝ (L b - dd b β 0) (dd c (dd a β) 0) +
      inner ℝ (L c - dd c β 0) (dd b (dd a β) 0)) := by
  have h := chain_three hq4 (smP (L := L) hβ) (pz h0) hq_one hq_three a b c
  rw [(p1 hβ a).self_of_nhds, (p1 hβ b).self_of_nhds, (p1 hβ c).self_of_nhds, (p2 hβ b c).self_of_nhds,
    (p2 hβ a c).self_of_nhds, (p2 hβ a b).self_of_nhds, hq_two, hq_two, hq_two] at h
  refine Eq.trans h ?_
  simp only [zero_sub, inner_neg_left, inner_neg_right]
  ring

/-- The fourth derivative of the coupling. -/
theorem cG_four (a b c d : E) : dd d (dd c (dd b (dd a (cG L β)))) 0 =
    dd (L d, dd d β 0) (dd (L c, dd c β 0) (dd (L b, dd b β 0) (dd (L a, dd a β 0) hq))) 0 +
      (inner ℝ (dd c (dd b β) 0) (dd d (dd a β) 0) + inner ℝ (dd d (dd b β) 0) (dd c (dd a β) 0) +
        inner ℝ (dd d (dd c β) 0) (dd b (dd a β) 0)) -
      (inner ℝ (dd d (dd c (dd b β)) 0) (L a - dd a β 0) + inner ℝ (L b - dd b β 0) (dd d (dd c (dd a β)) 0) +
        inner ℝ (L c - dd c β 0) (dd d (dd b (dd a β)) 0) + inner ℝ (L d - dd d β 0) (dd c (dd b (dd a β)) 0)) := by
  have h := chain_four hq4 (smP (L := L) hβ) (pz h0) hq_one hq_three a b c d
  rw [(p1 hβ a).self_of_nhds, (p1 hβ b).self_of_nhds, (p1 hβ c).self_of_nhds, (p1 hβ d).self_of_nhds,
    (p2 hβ b c).self_of_nhds, (p2 hβ a c).self_of_nhds, (p2 hβ a b).self_of_nhds, (p2 hβ a d).self_of_nhds,
    (p2 hβ b d).self_of_nhds, (p2 hβ c d).self_of_nhds, p3 hβ, p3 hβ, p3 hβ, p3 hβ] at h
  simp only [hq_two] at h
  refine Eq.trans h ?_
  simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- The cubic vertex of three retained directions vanishes. -/
theorem cG_rrr {a b c : E} (ha : Ret L β a) (hb : Ret L β b) (hc : Ret L β c) : dd c (dd b (dd a (cG L β))) 0 = 0 := by
  rw [cG_three hβ h0, ha, hb, hc]; simp

/-- **The cubic vertex with one general direction.** -/
theorem cG_xrr (x : E) {a b : E} (ha : Ret L β a) (hb : Ret L β b) :
    dd x (dd b (dd a (cG L β))) 0 = -inner ℝ (L x - dd x β 0) (dd b (dd a β) 0) := by
  rw [cG_three hβ h0, ha, hb]; simp

/-- **The quartic vertex of four retained directions is the sum over the pairings.** -/
theorem cG_rrrr {a b c d : E} (ha : Ret L β a) (hb : Ret L β b) (hc : Ret L β c) (hd : Ret L β d) :
    dd d (dd c (dd b (dd a (cG L β)))) 0 =
      inner ℝ (dd c (dd b β) 0) (dd d (dd a β) 0) + inner ℝ (dd d (dd b β) 0) (dd c (dd a β) 0) +
        inner ℝ (dd d (dd c β) 0) (dd b (dd a β) 0) := by
  rw [cG_four hβ h0, ha, hb, hc, hd, hq_four_diag]; simp

omit h0 in
private theorem gap_two {g : E} (hg : Gap β g) (a : E) : dd a (dd g β) 0 = 0 ∧ dd g (dd a β) 0 = 0 := by
  have e : dd a (dd g β) 0 = 0 := by
    rw [(dd_congr (F' := fun _ => (0 : Lie N)) hg a).self_of_nhds]; simp [dd]
  exact ⟨e, by rw [dd_comm (hβ.of_le (by norm_num)) a g, e]⟩

/-- The cubic vertex with two gapped directions vanishes. -/
theorem cG_ggx (x : E) {g g' : E} (hg : Gap β g) (hg' : Gap β g') : dd x (dd g' (dd g (cG L β))) 0 = 0 := by
  rw [cG_three hβ h0, (gap_two hβ hg x).1, (gap_two hβ hg' x).1, (gap_two hβ hg g').1]; simp

/-- **The coupling against Haar measure**: the contraction of two gapped directions of the quartic vertex is `-2` times the second
derivative of `-log J` (B:595-600). -/
theorem gap_haar (H : HaarChart N) {r r' : E} (hr : Ret L β r) (hr' : Ret L β r') (g : LieIdx N → E)
    (hg : ∀ γ, Gap β (g γ)) (hL : ∀ γ, L (g γ) = lieBasis N γ) :
    ∑ γ, dd r (dd r' (dd (g γ) (dd (g γ) (cG L β)))) 0 + 2 * dd (L r) (dd (L r') (logUpsilonNeg H)) 0 = 0 := by
  rw [← casimir H (L r) (L r')]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  have z0 : dd (g γ) β 0 = 0 := (hg γ).self_of_nhds
  have e1 : dd (g γ) (dd (g γ) β) 0 = 0 := (gap_two hβ (hg γ) (g γ)).1
  have e2 (a : E) : dd a (dd (g γ) β) 0 = 0 := (gap_two hβ (hg γ) a).1
  have e3 : dd r (dd r' (dd (g γ) β)) 0 = 0 := by
    have k : dd r' (dd (g γ) β) =ᶠ[𝓝 0] fun _ => 0 := by
      refine (dd_congr (F' := fun _ => (0 : Lie N)) (hg γ) r').trans (Eventually.of_forall fun u => ?_)
      simp [dd]
    rw [(dd_congr k r).self_of_nhds]; simp [dd]
  rw [cG_four hβ h0, hr, hr', hL, z0, e2, e2, e3, e1]
  simp

end Jets

end YMFlow.M3.Proofs.Ends
