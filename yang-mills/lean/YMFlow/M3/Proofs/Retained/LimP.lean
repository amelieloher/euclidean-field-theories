module

public import YMFlow.M3.Proofs.Retained.LimO

/-!
# x.retained, stage W5: the limits of the derivatives of `F₁` along the coarse lines

`lim_o1`, `lim_o2`: `TorL.line1` and `TorL.line2` in the limit of large tori.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace YMFlow.Lib.Haar
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

theorem half_lim {f : ℕ → T3} {a : T3} (h : Tendsto f atTop (𝓝 a)) : Tendsto (fun m => (1 / 2 : ℝ) • f m) atTop (𝓝 ((1 / 2 : ℝ) • a)) :=
  (tendsto_pi_nhds (f := fun m => (1 / 2 : ℝ) • f m) (g := (1 / 2 : ℝ) • a)).2 fun n =>
    ((tendsto_pi_nhds (f := f) (g := a)).1 h n).const_mul (1 / 2 : ℝ)

theorem sub_lim {f g : ℕ → T3} {a b : T3} (h : Tendsto f atTop (𝓝 a)) (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun m => f m - g m) atTop (𝓝 (a - b)) :=
  (tendsto_pi_nhds (f := fun m => f m - g m) (g := a - b)).2 fun n =>
    ((tendsto_pi_nhds (f := f) (g := a)).1 h n).sub ((tendsto_pi_nhds (f := g) (g := b)).1 h' n)

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ → ℕ+} {H : HaarChart N}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {θ : ℕ → ContDiffBump (0 : Lie N)} {R Kc : ∀ m, Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℕ → ℝ}
  (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m)) (A : ∀ m, Field (Torus (Lc m)) (Lie N))
  (hO : ∀ m e, extL K.b (K.fineSide (Lc m)) (cc m 0) e ∈ Bg N ∧ ‖extL K.b (K.fineSide (Lc m)) (cc m 0) e‖ < H.r)
  {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {F : ∀ m, Field (Torus (Lc m)) (SU N) → ℝ} {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) {κ κ' : ℕ → ℝ}
  (hF : ∀ m, ∀ B ∈ closedBall (0 : Field (Torus (Lc m)) (Lie N)) (r m), F m (expField B) - κ m = oneT H K W (Lc m) (θ m) (cc m) B - κ' m)
  {C' W2' : JLab N → JLab N → T3} {V3' : JLab N → JLab N → JLab N → T3} {V4' : JLab N → JLab N → JLab N → JLab N → T3}
  (hC : KerL (jSys K hL) (fun m => CJt K (W 0) (cc m) (A m)) C') (hV3 : V3L (jSys K hL) (fun m => V3t K (W 0) (cc m) (A m)) V3')
  (hw1 : GroL (jSys K hL) (fun m => w1J H K (W 1) (cc m) (A m)) fun _ => 0)
  {Y : FLab N → JLab N → T3} (hY : ∀ a, VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) (Y a))

include T hO hr hF hC hV3 hw1 hY

/-- **The limit of the first derivatives of `F₁`.** -/
theorem lim_o1 (a : FLab N) : Tendsto (fun m => tT fun s => fderiv ℝ (fun B => F m (expMul B (expField (s • A m)))) 0 (bT Lc a m)) atTop
    (𝓝 ((1 / 2 : ℝ) • tr (mm C' (cx (Y a) V3')))) := by
  simp only [fun m => (T m).line1 (A m) (hO m) (hr m) (hF m) (bT Lc a m)]
  have h1 := hw1.pr (hY a)
  have z : Retained.pr (fun _ : JLab N => (0 : T3)) (Y a) = 0 := (tsum_congr fun _ => zero_mul _).trans tsum_zero
  rw [z] at h1
  have h2 := h1.add (half_lim (hC.mm (hV3.cx (hY a))).tr)
  rw [zero_add] at h2
  exact h2

variable (hV4 : V4L (jSys K hL) (fun m => V4t K (W 0) (cc m) (A m)) V4') (hw2 : KerL (jSys K hL) (fun m => w2J H K (W 1) (cc m) (A m)) W2')
  {Z : FLab N → FLab N → JLab N → T3} (hZ : ∀ a b, VecL (jSys K hL) (fun m => zJ K (cc m) (A m) (bT Lc a m) (bT Lc b m)) (Z a b))

include hV4 hw2 hZ

/-- **The limit of the second derivatives of `F₁`.** -/
theorem lim_o2 (a b : FLab N) : Tendsto (fun m => tT fun s => D2 (fun B => F m (expMul B (expField (s • A m)))) 0 (bT Lc a m) (bT Lc b m)) atTop
    (𝓝 (pr (mv W2' (Y a)) (Y b) + (1 / 2 : ℝ) • (tr (mm C' (cx (ox (Y a) (Y b)) fun p => V4' p.1 p.2)) -
      tr (mm (mm (mm C' (cx (Y a) V3')) C') (cx (Y b) V3')) + tr (mm C' (cx (Z a b) V3'))))) := by
  simp only [fun m => (T m).line2 (A m) (hO m) (hr m) (hF m) (bT Lc a m) (bT Lc b m)]
  have h1 := hw1.pr (hZ a b)
  have z : Retained.pr (fun _ : JLab N => (0 : T3)) (Z a b) = 0 := (tsum_congr fun _ => zero_mul _).trans tsum_zero
  rw [z] at h1
  have m1 := hC.mm (hV3.cx (hY a))
  have h2 := ((hw2.mv (hY a)).pr (hY b)).add h1
  rw [add_zero] at h2
  exact h2.add (half_lim ((sub_lim (hC.mm (hV4.cx (hY a) (hY b))).tr ((m1.mmK hC).mm (hV3.cx (hY b))).tr).add (hC.mm (hV3.cx (hZ a b))).tr))

end YMFlow.M3.Proofs.Retained
