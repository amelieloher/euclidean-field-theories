module

public import YMFlow.M3.Proofs.Graphs.Loc
public import YMFlow.Lib.Critical.Critical11
public import YMFlow.Lib.LatticeSym.LatticeSym02
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.Graphs.RAA2

/-!
# x.graphs, stage 3c: the clauses of a gauge condition for a kernel with a geometric approximation by local functions
-/

@[expose] public section

namespace YMFlow.M3.Proofs.Graphs

open YMFlow.Lib.Graphs

open YMFlow Filter Topology
open scoped ContDiff ENNReal

variable {N : ℕ} {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R]

/-- The exponentials of the distances are summable. -/
def SumE (R : Type) [CommRing R] [CoordAbs R] : Prop :=
  ∀ (x : Pt R) (a : ℝ), 0 < a → Summable fun e : Link R => Real.exp (-(a * (pdist x e.1 : ℝ)))

theorem sumE_int : SumE ℤ := fun x a ha =>
  (YMFlow.Lib.Critical.summable_exp_link ha x).congr fun e => by rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps]

theorem sumE_torus (L : ℕ+) : SumE (Torus L) := fun x a _ => by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  exact Summable.of_finite

omit [YMFlow.M2.CoordAbsLaws R] in
theorem SumE.finite (h : SumE R) (x : Pt R) (n : ℕ) : {e : Link R | pdist x e.1 ≤ n}.Finite := by
  have h1 := (h x 1 one_pos).tendsto_cofinite_zero
  have h2 := h1.eventually (gt_mem_nhds (Real.exp_pos (-(n : ℝ))))
  refine Set.Finite.subset (Filter.eventually_cofinite.1 h2) fun e he => ?_
  rw [Set.mem_setOf_eq] at he ⊢
  rw [not_lt, one_mul]
  exact Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast he))

theorem Loc.sums [DecidableEq R] {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {M : ℕ → ℝ} (hM : ∀ l, 0 ≤ M l) (hR : SumE R)
    {x y : Pt R} {F : Field R (Lie N) → ℝ} (h : Loc q M x y fun A : AF R N => F fun e => A e) (l : ℕ)
    (v : Fin l → AF R N) :
    Summable (fun es : Fin l → Link R => |dirDeriv F 0 es (fun r => v r (es r))|) ∧
      iteratedFDeriv ℝ l (fun A : AF R N => F fun e => A e) 0 v =
        ∑' es : Fin l → Link R, dirDeriv F 0 es (fun r => v r (es r)) := by
  simp only [Loc.dirDeriv_eq h.contDiff]
  exact Loc.tsum_formula (h := h) hq hq1 hM (hR.finite x) (hR x) v

/-! ## Kernels which depend on one link only -/

theorem Loc.of_local {q : ℝ} (hq : 0 < q) {M : ℕ → ℝ} {x y : Pt R} {f : AF R N → ℝ} (hf : ContDiff ℝ ω f)
    (hdep : ∀ A A' : AF R N, (∀ e : Link R, e.1 = x → A e = A' e) → f A = f A') (hxy : 1 < pdist x y → ∀ A, f A = 0)
    (hM : ∀ l, ‖iteratedFDeriv ℝ l f 0‖ ≤ M l) : Loc q M x y f := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, f, contDiff_const, hf, fun A => (zero_add _).symm, fun _ _ _ => rfl, fun _ _ => rfl, fun l => ?_⟩
    simpa using hM l
  · refine ⟨f, fun _ => 0, hf, contDiff_const, fun A => (add_zero _).symm, fun A A' hA => hdep A A' fun e he => hA e ?_,
      fun h => hxy (by omega), fun l => ?_⟩
    · rw [he, YMFlow.Lib.Poly.pdist_self']; exact Nat.zero_le _
    · rw [iteratedFDeriv_fun_zero]
      simp only [Pi.zero_apply, norm_zero]
      have := (norm_nonneg _).trans (hM l)
      positivity

end YMFlow.M3.Proofs.Graphs
