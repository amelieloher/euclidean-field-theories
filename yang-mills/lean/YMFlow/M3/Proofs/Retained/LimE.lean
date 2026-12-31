module

public import YMFlow.M3.Proofs.Retained.LimD
public import YMFlow.M3.Proofs.Retained.Sum2

/-!
# x.retained, stage L2: the limits of the derivatives of `F₀` along a sequence of tori

`VL.tsum_lim`: the sums of vertices with `d` labels against `d` vectors converge to the sums on `ℤ⁴`. `lim3`, `lim4`: hence the third and the fourth
derivatives of `F₀` along a line of coarse fields converge to the energies of the on-shell vectors on `ℤ⁴`.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology
open YMFlow.Lib.Laplace
open YMFlow.Lib.Taylor hiding D3
open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Critical hiding hJ rJ
open scoped Classical

namespace YMFlow.M3.Proofs.Retained

open Cr VX

section Gen

variable {L : ℕ → ℕ+} {I : Type} {J : ℕ → Type} {S : Sys L I J}

/-- Configurations of `d` labels. -/
def lftP (S : Lft I J) (d : ℕ) : Lft (Fin d → I) fun m => Fin d → J m where
  pr m i := fun r => S.pr m (i r)
  lf m j := fun r => S.lf m (j r)
  pr_lf m j := funext fun r => S.pr_lf m (j r)
  lf_ev i := (eventually_all.2 fun r => S.lf_ev (i r)).mono fun _ h => funext h

/-- **The sums over `d` labels converge.** -/
theorem VL.tsum_lim {d : ℕ} {V : ∀ m, (Fin d → J m) → T3} {V' : (Fin d → I) → T3} (hV : VL S V V') {x : Fin d → ∀ m, J m → T3}
    {x' : Fin d → I → T3} (hx : ∀ r, VecL S (x r) (x' r)) :
    Tendsto (fun m => ∑' i, V m i * ∏ r, x r m (i r)) atTop (𝓝 (∑' i, V' i * ∏ r, x' r (i r))) := by
  choose ε hε C hC h1 using fun r => (hx r).bd
  obtain ⟨δ, hδ1, hδ0⟩ : ∃ δ : ℝ, (∀ r, δ ≤ ε r) ∧ 0 < δ :=
    ((eventually_all.2 fun r => mem_of_superset (Ioc_mem_nhdsGT (hε r)) fun _ h => h.2).and self_mem_nhdsWithin).exists
  obtain ⟨κ, hκ, h2⟩ := hV.bd
  obtain ⟨D, hD, h2⟩ := h2 (δ / 2) (half_pos hδ0)
  have hs := (YMFlow.Lib.Series.summable_pi_prod_dep d (fun _ => I) (fun r i => C r * Real.exp (-(δ / 2 * (pdist (S.pos i) 0 : ℝ))))
    (fun r => (S.sm _ (half_pos hδ0)).mul_left _) fun r i => mul_nonneg (hC r) (Real.exp_pos _).le).mul_left D
  refine tan3 (lftP S.toLft d) hs (fun i => mul_nonneg hD (Finset.prod_nonneg fun r _ => mul_nonneg (hC r) (Real.exp_pos _).le)) ?_
    fun i => (hV.lim i).mul (tendsto_finsetProd _ fun r _ => (hx r).lim (i r))
  filter_upwards [h2, eventually_all.2 h1] with m h2 h1 i
  have h3 : ∏ r, n3 (x r m (i r)) ≤ ∏ r, C r * Real.exp (-(δ * S.nT m (i r))) :=
    Finset.prod_le_prod (fun r _ => n3_nonneg _) fun r _ => (h1 r _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hδ1 r) (S.nT_nonneg _ _)))) (hC r))
  have h4 : n3 (V m i) ≤ D * Real.exp (δ / 2 * ∑ r, S.nT m (i r)) := (h2 i).trans (exp_drop hD (mul_nonneg hκ.le (ndS_nonneg _ _)))
  calc _ ≤ n3 (V m i) * ∏ r, n3 (x r m (i r)) := (n3_mul_le _ _).trans (mul_le_mul_of_nonneg_left (n3_prod _ _) (n3_nonneg _))
    _ ≤ D * Real.exp (δ / 2 * ∑ r, S.nT m (i r)) * ∏ r, C r * Real.exp (-(δ * S.nT m (i r))) :=
        mul_le_mul h4 h3 (Finset.prod_nonneg fun _ _ => n3_nonneg _) (by positivity)
    _ = D * ∏ r, C r * Real.exp (-(δ / 2 * S.nT m (i r))) := by
        rw [Finset.mul_sum, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
    _ = _ := by
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← S.nT_lf]; rfl

end Gen

section Fin

variable {J : Type} [Fintype J]

/-- A cubic energy on finitely many labels as one sum. -/
theorem fin3 {V : (Fin 3 → J) → T3} {A : J → J → J → T3} (h : ∀ k a b, A k a b = V ![k, b, a]) (x : Fin 3 → J → T3) :
    pr (mv (cx (x 0) A) (x 1)) (x 2) = ∑' i, V i * ∏ r, x r (i r) := by
  rw [← (eq3 J).symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  unfold pr
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mv_fin, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show cx (x 0) A a b = ∑ k, x 0 k * A k a b from tsum_fintype _, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, Fin.prod_univ_three]
  show _ = V ![k, b, a] * (x 0 k * x 1 b * x 2 a)
  ring

/-- A quartic vertex on finitely many labels as one sum. -/
theorem fin4 {V : (Fin 4 → J) → T3} {A : J → J → J → J → T3} (h : ∀ k l a b, A k l a b = V ![k, l, b, a]) (x : Fin 4 → J → T3) :
    pr (mv (cx (ox (x 0) (x 1)) fun p => A p.1 p.2) (x 2)) (x 3) = ∑' i, V i * ∏ r, x r (i r) := by
  rw [← (eq4 J).symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  unfold pr
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mv_fin, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show cx (ox (x 0) (x 1)) (fun p => A p.1 p.2) a b = ∑ k : J × J, ox (x 0) (x 1) k * A k.1 k.2 a b from tsum_fintype _, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h, Fin.prod_univ_four]
  show _ = V ![k.1, k.2, b, a] * (x 0 k.1 * x 1 k.2 * x 2 b * x 3 a)
  unfold ox
  ring

end Fin

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {K : Construction N ε} {W : Fin 3 → LocalAction N c Cj} {Lc : ℕ → ℕ+} {H : HaarChart N}
  {cc : ∀ m, Field (Torus (Lc m)) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N)}
  {θ : ℕ → ContDiffBump (0 : Lie N)} {R Kc : ∀ m, Set (EuclideanSpace ℝ (FreeT K.b (K.fineSide (Lc m)) × LieIdx N))} {r₀ r₁ ρ₀ lam ρ : ℕ → ℝ}
  (T : ∀ m, TorL H K W (θ m) (cc m) (R m) (Kc m) (r₀ m) (r₁ m) (ρ₀ m) (lam m) (ρ m)) (A : ∀ m, Field (Torus (Lc m)) (Lie N))
  {hL : Tendsto (fun m => (Lc m : ℕ)) atTop atTop} {F : ∀ m, Field (Torus (Lc m)) (SU N) → ℝ} {r : ℕ → ℝ} (hr : ∀ m, 0 < r m) {κ κ' : ℕ → ℝ}
  (hF : ∀ m, ∀ B ∈ closedBall (0 : Field (Torus (Lc m)) (Lie N)) (r m),
    F m (expField B) - κ m = phiT K (W 0) (Lc m) (θ m) (cc m B, B) - κ' m)
  {V3' : (Fin 3 → JLab N) → T3} (hV3 : VL (jSys K hL) (fun m (is : Fin 3 → JT K (Lc m)) => VT K (W 0) (cc m) (A m) is) V3')
  {Y : FLab N → JLab N → T3} (hY : ∀ a, VecL (jSys K hL) (fun m => yJ K (cc m) (A m) (bT Lc a m)) (Y a))

/-- The sum of a vertex of `ℤ⁴` against vectors. -/
def eV {I : Type} {d : ℕ} (V : (Fin d → I) → T3) (x : Fin d → I → T3) : T3 := ∑' i, V i * ∏ r, x r (i r)

theorem swap3 {I : Type} (k a b : I) : (fun r => ![k, a, b] (Equiv.swap 1 2 r)) = ![k, b, a] := by funext r; fin_cases r <;> rfl

theorem swap4 {I : Type} (k l a b : I) : (fun r => ![k, l, a, b] (Equiv.swap 2 3 r)) = ![k, l, b, a] := by funext r; fin_cases r <;> rfl

include hV3 in
/-- A cubic term along the tori. -/
theorem lim_cub {x : Fin 3 → ∀ m, JT K (Lc m) → T3} {x' : Fin 3 → JLab N → T3} (hx : ∀ r, VecL (jSys K hL) (x r) (x' r)) :
    Tendsto (fun m => pr (mv (cx (x 0 m) (V3t K (W 0) (cc m) (A m))) (x 1 m)) (x 2 m)) atTop (𝓝 (eV V3' x')) := by
  refine (hV3.tsum_lim hx).congr fun m => (fin3 (V := VT K (W 0) (cc m) (A m)) (fun k a b => ?_) fun r => x r m).symm
  rw [V3t_VT, swap3]

include T hr hF hV3 hY

/-- **The third derivatives of `F₀` converge to the cubic energy.** -/
theorem lim3 (a : Fin 3 → FLab N) : Tendsto (fun m => tT fun s => iteratedFDeriv ℝ 3 (fun B => F m (expMul B (expField (s • A m)))) 0
    fun i => bT Lc (a i) m) atTop (𝓝 (eV V3' fun i => Y (a i))) := by
  refine (lim_cub (W := W) (hL := hL) A hV3 (x := fun i m => yJ K (cc m) (A m) (bT Lc (a i) m)) fun i => hY (a i)).congr fun m => ?_
  rw [← (T m).line3 (A m) (hr m) (hF m) (bT Lc (a 0) m) (bT Lc (a 1) m) (bT Lc (a 2) m)]
  refine congrArg tT (funext fun s => (D3_it _ _ _ _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

variable {V4' : (Fin 4 → JLab N) → T3} (hV4 : VL (jSys K hL) (fun m (is : Fin 4 → JT K (Lc m)) => VT K (W 0) (cc m) (A m) is) V4')
  {Z : FLab N → FLab N → JLab N → T3} (hZ : ∀ a b, VecL (jSys K hL) (fun m => zJ K (cc m) (A m) (bT Lc a m) (bT Lc b m)) (Z a b))

include hV4 hZ

/-- **The fourth derivatives of `F₀` converge to the quartic energy.** -/
theorem lim4 (a : Fin 4 → FLab N) : Tendsto (fun m => tT fun s => iteratedFDeriv ℝ 4 (fun B => F m (expMul B (expField (s • A m)))) 0
    fun i => bT Lc (a i) m) atTop (𝓝 ((eV V4' fun i => Y (a i)) + eV V3' ![Z (a 0) (a 1), Y (a 2), Y (a 3)] +
      eV V3' ![Y (a 1), Z (a 0) (a 2), Y (a 3)] + eV V3' ![Y (a 0), Z (a 1) (a 2), Y (a 3)])) := by
  have hy := fun i => hY (a i)
  have e0 : Tendsto (fun m => pr (mv (cx (ox (yJ K (cc m) (A m) (bT Lc (a 0) m)) (yJ K (cc m) (A m) (bT Lc (a 1) m)))
      fun p => V4t K (W 0) (cc m) (A m) p.1 p.2) (yJ K (cc m) (A m) (bT Lc (a 2) m))) (yJ K (cc m) (A m) (bT Lc (a 3) m))) atTop
      (𝓝 (eV V4' fun i => Y (a i))) := by
    refine (hV4.tsum_lim (x := fun i m => yJ K (cc m) (A m) (bT Lc (a i) m)) hy).congr fun m =>
      (fin4 (V := VT K (W 0) (cc m) (A m)) (fun k l a b => ?_) fun i => yJ K (cc m) (A m) (bT Lc (a i) m)).symm
    rw [V4t_VT, swap4]
  have t : ∀ {u v w : ∀ m, JT K (Lc m) → T3} {u' v' w' : JLab N → T3}, VecL (jSys K hL) u u' → VecL (jSys K hL) v v' → VecL (jSys K hL) w w' →
      Tendsto (fun m => pr (mv (cx (u m) (V3t K (W 0) (cc m) (A m))) (v m)) (w m)) atTop (𝓝 (eV V3' ![u', v', w'])) := fun hu hv hw =>
    lim_cub (W := W) (hL := hL) A hV3 (x := ![_, _, _]) fun i => by
      fin_cases i
      · exact hu
      · exact hv
      · exact hw
  refine (((e0.add (t (hZ (a 0) (a 1)) (hy 2) (hy 3))).add (t (hy 1) (hZ (a 0) (a 2)) (hy 3))).add (t (hy 0) (hZ (a 1) (a 2)) (hy 3))).congr
    fun m => ?_
  rw [← (T m).line4 (A m) (hr m) (hF m) (bT Lc (a 0) m) (bT Lc (a 1) m) (bT Lc (a 2) m) (bT Lc (a 3) m)]
  refine congrArg tT (funext fun s => (D4_it _ _ _ _ _ _).trans (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

end YMFlow.M3.Proofs.Retained
