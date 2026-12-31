module

public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Ward.Ward08

/-!
# l.compare: the functional and its variation as single sums

On a space of fields whose sums converge absolutely, (e.functional) and (e.var) are linear combinations of sums over the
labels of all slots, with values in the power series up to `t²`.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {F Gp C CG : Type} {S : LoopSpace F Gp C CG} {G dG : Fin 3 → F → F → ℝ} {Nk dN : Fin 3 → Gp → F → ℝ}

theorem sm_of_coef {ι : Type} {f : ι → T3} {g : Fin 3 → ι → ℝ} (h : ∀ n, Summable fun i => |g n i|) (e : ∀ n i, g n i = f i n) : Sm f :=
  Sm.of_abs fun n => (h n).congr fun i => by rw [e]

section Inner

variable (hw : WardAbsConv S G Nk)

include hw

theorem in_phi4 (i j : F) : Sm fun p : F × F => T3.mk (S.phiV 4 ![i, j, p.1, p.2]) * tl G p.1 p.2 :=
  sm_of_coef (fun n => ((hw n).2.1 i j).1) fun _ _ => T3.coefProd_two _ _ _

theorem in_gg (i j : F) : Sm fun p : Fin 4 → F => tl G (p 0) (p 1) * T3.mk (S.phiV 3 ![i, p 1, p 2]) * tl G (p 2) (p 3) *
    T3.mk (S.phiV 3 ![j, p 3, p 0]) :=
  sm_of_coef (fun n => ((hw n).2.1 i j).2.1) fun _ _ => T3.coefProd_four _ _ _ _ _

theorem in_d2 (i j : F) : Sm fun p : Gp × F => tl Nk p.1 p.2 * T3.mk (S.dV 2 ![i, j] p.2 p.1) :=
  sm_of_coef (fun n => ((hw n).2.1 i j).2.2.1) fun _ _ => T3.coefProd_two _ _ _

theorem in_nn (i j : F) : Sm fun p : Gp × F × Gp × F => tl Nk p.1 p.2.1 * T3.mk (S.dV 1 ![i] p.2.1 p.2.2.1) * tl Nk p.2.2.1 p.2.2.2 *
    T3.mk (S.dV 1 ![j] p.2.2.2 p.1) :=
  sm_of_coef (fun n => ((hw n).2.1 i j).2.2.2) fun _ _ => T3.coefProd_four _ _ _ _ _

theorem in_y1 (k : F) (φ : Gp) : Sm fun pq : (F × F) × (Gp × F) => T3.mk (S.dV 1 ![pq.1.1] k pq.2.1) * tl Nk pq.2.1 pq.2.2 *
    T3.mk (S.dV 1 ![pq.1.2] pq.2.2 φ) * tl G pq.1.1 pq.1.2 :=
  sm_of_coef (fun n => ((hw n).2.2.1 k φ).1) fun _ _ => T3.coefProd_four _ _ _ _ _

theorem in_y2 (k : F) (φ : Gp) : Sm fun p : F × F => T3.mk (S.dV 2 ![p.1, p.2] k φ) * tl G p.1 p.2 :=
  sm_of_coef (fun n => ((hw n).2.2.1 k φ).2) fun _ _ => T3.coefProd_two _ _ _

/-- `Σ_{ij}` as a power series. -/
theorem sigma_T3 (i j : F) : T3.mk (fun m => S.cutSigma G Nk i j m) = T3.mk (S.wV 2 ![i, j]) +
    (1 / 2 : ℝ) • ∑' p : F × F, T3.mk (S.phiV 4 ![i, j, p.1, p.2]) * tl G p.1 p.2 -
    (1 / 2 : ℝ) • ∑' p : Fin 4 → F, tl G (p 0) (p 1) * T3.mk (S.phiV 3 ![i, p 1, p 2]) * tl G (p 2) (p 3) *
      T3.mk (S.phiV 3 ![j, p 3, p 0]) -
    ∑' p : Gp × F, tl Nk p.1 p.2 * T3.mk (S.dV 2 ![i, j] p.2 p.1) +
    ∑' p : Gp × F × Gp × F, tl Nk p.1 p.2.1 * T3.mk (S.dV 1 ![i] p.2.1 p.2.2.1) * tl Nk p.2.2.1 p.2.2.2 *
      T3.mk (S.dV 1 ![j] p.2.2.2 p.1) := by
  refine T3.ext fun n => ?_
  simp only [T3.add_ap, T3.sub_ap, T3.smul_ap, T3.mk_apply, LoopSpace.cutSigma]
  rw [tsum_of_sm (n := n) (in_phi4 hw i j) fun _ => T3.coefProd_two _ _ _,
    tsum_of_sm (n := n) (in_gg hw i j) fun _ => T3.coefProd_four _ _ _ _ _,
    tsum_of_sm (n := n) (in_d2 hw i j) fun _ => T3.coefProd_two _ _ _,
    tsum_of_sm (n := n) (in_nn hw i j) fun _ => T3.coefProd_four _ _ _ _ _]

/-- `𝒴` as a power series. -/
theorem y_T3 (k : F) (φ : Gp) : T3.mk (fun m => S.cutY G Nk k φ m) =
    ∑' pq : (F × F) × (Gp × F), T3.mk (S.dV 1 ![pq.1.1] k pq.2.1) * tl Nk pq.2.1 pq.2.2 *
      T3.mk (S.dV 1 ![pq.1.2] pq.2.2 φ) * tl G pq.1.1 pq.1.2 -
    (1 / 2 : ℝ) • ∑' p : F × F, T3.mk (S.dV 2 ![p.1, p.2] k φ) * tl G p.1 p.2 := by
  have h1 := in_y1 hw k φ
  have h2 := in_y2 hw k φ
  rw [h1.tsum_prod, ← tsum_const_smul'' (1 / 2 : ℝ), ← h1.iter.summable.tsum_sub (h2.smul (1 / 2)).summable]
  refine T3.ext fun n => ?_
  refine tsum_of_sm (h1.iter.sub (h2.smul (1 / 2))) fun p => ?_
  rw [T3.sub_ap, T3.smul_ap]
  exact congrArg₂ (· - ·) (tsum_of_sm (n := n) (h1.fst p) fun _ => T3.coefProd_four _ _ _ _ _)
    (congrArg (1 / 2 * ·) (T3.coefProd_two _ _ _))

end Inner

/-- The seven sums of the variation (e.var) converge absolutely. -/
structure FvSm (S : LoopSpace F Gp C CG) (G dG : Fin 3 → F → F → ℝ) (Nk dN : Fin 3 → Gp → F → ℝ) : Prop where
  s1 : Sm fun p : C × F => T3.mk (S.wV 2 ![S.cell p.1, p.2]) * tl dG p.2 (S.cell p.1)
  s2 : Sm fun q : (C × F) × (F × F) => T3.mk (S.phiV 4 ![S.cell q.1.1, q.1.2, q.2.1, q.2.2]) * tl G q.2.1 q.2.2 *
    tl dG q.1.2 (S.cell q.1.1)
  s3 : Sm fun q : (C × F) × (Fin 4 → F) => tl G (q.2 0) (q.2 1) * T3.mk (S.phiV 3 ![S.cell q.1.1, q.2 1, q.2 2]) *
    tl G (q.2 2) (q.2 3) * T3.mk (S.phiV 3 ![q.1.2, q.2 3, q.2 0]) * tl dG q.1.2 (S.cell q.1.1)
  s4 : Sm fun q : (C × F) × (Gp × F) => tl Nk q.2.1 q.2.2 * T3.mk (S.dV 2 ![S.cell q.1.1, q.1.2] q.2.2 q.2.1) *
    tl dG q.1.2 (S.cell q.1.1)
  s5 : Sm fun q : (C × F) × (Gp × F × Gp × F) => tl Nk q.2.1 q.2.2.1 * T3.mk (S.dV 1 ![S.cell q.1.1] q.2.2.1 q.2.2.2.1) *
    tl Nk q.2.2.2.1 q.2.2.2.2 * T3.mk (S.dV 1 ![q.1.2] q.2.2.2.2 q.2.1) * tl dG q.1.2 (S.cell q.1.1)
  s6 : Sm fun q : (CG × F) × (F × F) × (Gp × F) => tl dN (S.gcell q.1.1) q.1.2 * (T3.mk (S.dV 1 ![q.2.1.1] q.1.2 q.2.2.1) *
    tl Nk q.2.2.1 q.2.2.2 * T3.mk (S.dV 1 ![q.2.1.2] q.2.2.2 (S.gcell q.1.1)) * tl G q.2.1.1 q.2.1.2)
  s7 : Sm fun q : (CG × F) × (F × F) => tl dN (S.gcell q.1.1) q.1.2 * (T3.mk (S.dV 2 ![q.2.1, q.2.2] q.1.2 (S.gcell q.1.1)) *
    tl G q.2.1 q.2.2)

theorem tsum_mul_r {ι : Type} {f : ι → T3} (h : Sm f) (a : T3) : (∑' i, f i) * a = ∑' i, f i * a := (h.summable.tsum_mul_right a).symm

theorem tsum_mul_l {ι : Type} {f : ι → T3} (h : Sm f) (a : T3) : a * (∑' i, f i) = ∑' i, a * f i := (h.summable.tsum_mul_left a).symm

/-- A sum of a product with an inner sum is the sum over the pairs. -/
theorem flat_r {ι κ : Type} {f : ι → κ → T3} {a : ι → T3} (h : ∀ i, Sm (f i)) (hp : Sm fun p : ι × κ => f p.1 p.2 * a p.1) :
    (Sm fun i => (∑' k, f i k) * a i) ∧ ∑' i, (∑' k, f i k) * a i = ∑' p : ι × κ, f p.1 p.2 * a p.1 := by
  have e : (fun i => (∑' k, f i k) * a i) = fun i => ∑' k, f i k * a i := funext fun i => tsum_mul_r (h i) (a i)
  rw [e]
  exact ⟨hp.iter, hp.tsum_prod.symm⟩

theorem flat_l {ι κ : Type} {f : ι → κ → T3} {a : ι → T3} (h : ∀ i, Sm (f i)) (hp : Sm fun p : ι × κ => a p.1 * f p.1 p.2) :
    (Sm fun i => a i * ∑' k, f i k) ∧ ∑' i, a i * ∑' k, f i k = ∑' p : ι × κ, a p.1 * f p.1 p.2 := by
  have e : (fun i => a i * ∑' k, f i k) = fun i => ∑' k, a i * f i k := funext fun i => tsum_mul_l (h i) (a i)
  rw [e]
  exact ⟨hp.iter, hp.tsum_prod.symm⟩

/-- The first trace of (e.var), split. -/
theorem fv_sig (hw : WardAbsConv S G Nk) (a1 : Sm fun p : C × F => T3.mk (S.wV 2 ![S.cell p.1, p.2]) * tl dG p.2 (S.cell p.1))
    (a2 : Sm fun p : C × F => (∑' q : F × F, T3.mk (S.phiV 4 ![S.cell p.1, p.2, q.1, q.2]) * tl G q.1 q.2) * tl dG p.2 (S.cell p.1))
    (a3 : Sm fun p : C × F => (∑' q : Fin 4 → F, tl G (q 0) (q 1) * T3.mk (S.phiV 3 ![S.cell p.1, q 1, q 2]) * tl G (q 2) (q 3) *
      T3.mk (S.phiV 3 ![p.2, q 3, q 0])) * tl dG p.2 (S.cell p.1))
    (a4 : Sm fun p : C × F => (∑' q : Gp × F, tl Nk q.1 q.2 * T3.mk (S.dV 2 ![S.cell p.1, p.2] q.2 q.1)) * tl dG p.2 (S.cell p.1))
    (a5 : Sm fun p : C × F => (∑' q : Gp × F × Gp × F, tl Nk q.1 q.2.1 * T3.mk (S.dV 1 ![S.cell p.1] q.2.1 q.2.2.1) *
      tl Nk q.2.2.1 q.2.2.2 * T3.mk (S.dV 1 ![p.2] q.2.2.2 q.1)) * tl dG p.2 (S.cell p.1)) (n : Fin 3) :
    ∑' p : C × F, coefProd ![fun m => S.cutSigma G Nk (S.cell p.1) p.2 m, fun m => dG m p.2 (S.cell p.1)] n =
    (∑' p : C × F, T3.mk (S.wV 2 ![S.cell p.1, p.2]) * tl dG p.2 (S.cell p.1)) n +
    1 / 2 * (∑' p : C × F, (∑' q : F × F, T3.mk (S.phiV 4 ![S.cell p.1, p.2, q.1, q.2]) * tl G q.1 q.2) * tl dG p.2 (S.cell p.1)) n -
    1 / 2 * (∑' p : C × F, (∑' q : Fin 4 → F, tl G (q 0) (q 1) * T3.mk (S.phiV 3 ![S.cell p.1, q 1, q 2]) * tl G (q 2) (q 3) *
      T3.mk (S.phiV 3 ![p.2, q 3, q 0])) * tl dG p.2 (S.cell p.1)) n -
    (∑' p : C × F, (∑' q : Gp × F, tl Nk q.1 q.2 * T3.mk (S.dV 2 ![S.cell p.1, p.2] q.2 q.1)) * tl dG p.2 (S.cell p.1)) n +
    (∑' p : C × F, (∑' q : Gp × F × Gp × F, tl Nk q.1 q.2.1 * T3.mk (S.dV 1 ![S.cell p.1] q.2.1 q.2.2.1) *
      tl Nk q.2.2.1 q.2.2.2 * T3.mk (S.dV 1 ![p.2] q.2.2.2 q.1)) * tl dG p.2 (S.cell p.1)) n := by
  have g := (((a1.summable.hasSum.add (a2.summable.hasSum.const_smul (1 / 2 : ℝ))).sub (a3.summable.hasSum.const_smul (1 / 2 : ℝ))).sub a4.summable.hasSum).add a5.summable.hasSum
  have e := congrFun g.tsum_eq n
  simp only [T3.add_ap, T3.sub_ap, T3.smul_ap] at e
  rw [← e]
  refine tsum_of_sm ((((a1.add (a2.smul (1 / 2))).sub (a3.smul (1 / 2))).sub a4).add a5) fun p => ?_
  rw [T3.coefProd_two, sigma_T3 hw]
  refine congrFun ?_ n
  change _ * tl dG p.2 (S.cell p.1) = _
  simp only [add_mul, sub_mul, YMFlow.Lib.Ward.VD.smul_mul_T3]

/-- The second trace of (e.var), split. -/
theorem fv_y (hw : WardAbsConv S G Nk)
    (a6 : Sm fun p : CG × F => tl dN (S.gcell p.1) p.2 * ∑' q : (F × F) × (Gp × F), T3.mk (S.dV 1 ![q.1.1] p.2 q.2.1) *
      tl Nk q.2.1 q.2.2 * T3.mk (S.dV 1 ![q.1.2] q.2.2 (S.gcell p.1)) * tl G q.1.1 q.1.2)
    (a7 : Sm fun p : CG × F => tl dN (S.gcell p.1) p.2 * ∑' q : F × F, T3.mk (S.dV 2 ![q.1, q.2] p.2 (S.gcell p.1)) * tl G q.1 q.2)
    (n : Fin 3) :
    ∑' p : CG × F, coefProd ![fun m => dN m (S.gcell p.1) p.2, fun m => S.cutY G Nk p.2 (S.gcell p.1) m] n =
    (∑' p : CG × F, tl dN (S.gcell p.1) p.2 * ∑' q : (F × F) × (Gp × F), T3.mk (S.dV 1 ![q.1.1] p.2 q.2.1) *
      tl Nk q.2.1 q.2.2 * T3.mk (S.dV 1 ![q.1.2] q.2.2 (S.gcell p.1)) * tl G q.1.1 q.1.2) n -
    1 / 2 * (∑' p : CG × F, tl dN (S.gcell p.1) p.2 * ∑' q : F × F, T3.mk (S.dV 2 ![q.1, q.2] p.2 (S.gcell p.1)) * tl G q.1 q.2) n := by
  have e := congrFun (a6.summable.hasSum.sub (a7.summable.hasSum.const_smul (1 / 2 : ℝ))).tsum_eq n
  simp only [T3.sub_ap, T3.smul_ap] at e
  rw [← e]
  refine tsum_of_sm (a6.sub (a7.smul (1 / 2))) fun p => ?_
  rw [T3.coefProd_two, y_T3 hw]
  refine congrFun ?_ n
  change tl dN (S.gcell p.1) p.2 * _ = _
  simp only [mul_sub, YMFlow.Lib.Ward.VD.mul_smul_T3]

/-- **(e.var) as a combination of sums over the labels of all slots.** -/
theorem fv_flat (hw : WardAbsConv S G Nk) (h : FvSm S G dG Nk dN) (n : Fin 3) : S.functionalVar G Nk dG dN n =
    ((1 / 2 : ℝ) • (∑' p : C × F, T3.mk (S.wV 2 ![S.cell p.1, p.2]) * tl dG p.2 (S.cell p.1)) +
      (1 / 4 : ℝ) • (∑' q : (C × F) × (F × F), T3.mk (S.phiV 4 ![S.cell q.1.1, q.1.2, q.2.1, q.2.2]) * tl G q.2.1 q.2.2 *
        tl dG q.1.2 (S.cell q.1.1)) -
      (1 / 4 : ℝ) • (∑' q : (C × F) × (Fin 4 → F), tl G (q.2 0) (q.2 1) * T3.mk (S.phiV 3 ![S.cell q.1.1, q.2 1, q.2 2]) *
        tl G (q.2 2) (q.2 3) * T3.mk (S.phiV 3 ![q.1.2, q.2 3, q.2 0]) * tl dG q.1.2 (S.cell q.1.1)) -
      (1 / 2 : ℝ) • (∑' q : (C × F) × (Gp × F), tl Nk q.2.1 q.2.2 * T3.mk (S.dV 2 ![S.cell q.1.1, q.1.2] q.2.2 q.2.1) *
        tl dG q.1.2 (S.cell q.1.1)) +
      (1 / 2 : ℝ) • (∑' q : (C × F) × (Gp × F × Gp × F), tl Nk q.2.1 q.2.2.1 *
        T3.mk (S.dV 1 ![S.cell q.1.1] q.2.2.1 q.2.2.2.1) * tl Nk q.2.2.2.1 q.2.2.2.2 *
        T3.mk (S.dV 1 ![q.1.2] q.2.2.2.2 q.2.1) * tl dG q.1.2 (S.cell q.1.1)) +
      (∑' q : (CG × F) × (F × F) × (Gp × F), tl dN (S.gcell q.1.1) q.1.2 * (T3.mk (S.dV 1 ![q.2.1.1] q.1.2 q.2.2.1) *
        tl Nk q.2.2.1 q.2.2.2 * T3.mk (S.dV 1 ![q.2.1.2] q.2.2.2 (S.gcell q.1.1)) * tl G q.2.1.1 q.2.1.2)) -
      (1 / 2 : ℝ) • ∑' q : (CG × F) × (F × F), tl dN (S.gcell q.1.1) q.1.2 *
        (T3.mk (S.dV 2 ![q.2.1, q.2.2] q.1.2 (S.gcell q.1.1)) * tl G q.2.1 q.2.2)) n := by
  obtain ⟨a2, e2⟩ := flat_r (a := fun p : C × F => tl dG p.2 (S.cell p.1)) (fun p : C × F => in_phi4 hw (S.cell p.1) p.2) h.s2
  obtain ⟨a3, e3⟩ := flat_r (a := fun p : C × F => tl dG p.2 (S.cell p.1)) (fun p : C × F => in_gg hw (S.cell p.1) p.2) h.s3
  obtain ⟨a4, e4⟩ := flat_r (a := fun p : C × F => tl dG p.2 (S.cell p.1)) (fun p : C × F => in_d2 hw (S.cell p.1) p.2) h.s4
  obtain ⟨a5, e5⟩ := flat_r (a := fun p : C × F => tl dG p.2 (S.cell p.1)) (fun p : C × F => in_nn hw (S.cell p.1) p.2) h.s5
  obtain ⟨a6, e6⟩ := flat_l (a := fun p : CG × F => tl dN (S.gcell p.1) p.2) (fun p : CG × F => in_y1 hw p.2 (S.gcell p.1)) h.s6
  obtain ⟨a7, e7⟩ := flat_l (a := fun p : CG × F => tl dN (S.gcell p.1) p.2) (fun p : CG × F => in_y2 hw p.2 (S.gcell p.1)) h.s7
  rw [← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  unfold LoopSpace.functionalVar
  rw [fv_sig hw h.s1 a2 a3 a4 a5, fv_y hw a6 a7]
  simp only [T3.add_ap, T3.sub_ap, T3.smul_ap]
  ring

end YMFlow.M3.Proofs.Compare
