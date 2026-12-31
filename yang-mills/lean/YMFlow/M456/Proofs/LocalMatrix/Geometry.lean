module

public import YMFlow.M456.Proofs.LocalMatrix.WTerm
public import YMFlow.M1.Statements.Energy
public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.LatticeSym.LatticeSym03
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.Torus.Torus03
import YMFlow.Lib.Graphs.RW1
import YMFlow.Lib.Misc.Misc01

/-!
# l.localmatrix: the tree gauge rooted at an end point

For a term `(z, X)` and links `e = τ_z(l₀)`, `f = τ_z(l₁)` (`l₀, l₁ ∈ X`), the tree gauge `g` of the cube
of radius `R = diam X + 1` rooted at the lexicographically smaller of the initial points `x`, `y` of `e`,
`f` has `g(x) U[x,y] = g(y)` (`U[x,y]` = `transportProd`) and, if `4R < L`, `|(gU)_l| ≤ 3Rδ` on the links
`τ_z(X)` (M1 TreeGauge, (e.treegauge)), where `δ = e^{c(2 diam X + 1)} Σ_p e^{-c dist(x,p)} |U(p)|`
bounds the plaquettes of the cube. With a logarithm of `SU(N)` and `transfer`, `abs_term_le_good`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.LocalMatrix

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem abs_sub_le_sdiam {X : Finset (Link ℤ)} {l l' : Link ℤ} (hl : l ∈ X) (hl' : l' ∈ X) (α : Dir) :
    |l.1 α - l'.1 α| ≤ (sdiam X : ℤ) := by
  have h1 : ldist l l' ≤ sdiam X := by
    unfold sdiam
    exact Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (b := (l, l')) (Finset.mem_product.2 ⟨hl, hl'⟩)
  have h2 := YMFlow.Lib.LatticeSym.cabs_le_pdist l.1 l'.1 α
  have h3 : (l.1 α - l'.1 α).natAbs ≤ sdiam X := h2.trans h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h3

theorem tau_fst_eq (z : Pt (Torus L)) (l l' : Link ℤ) :
    (YMFlow.Lib.SUChart.tau L z l).1 = (YMFlow.Lib.SUChart.tau L z l').1 + proj L (l.1 - l'.1) := by
  funext i
  simp only [YMFlow.Lib.SUChart.tau, projLink, proj, Pi.add_apply, Pi.sub_apply]
  push_cast
  ring

theorem tau_sub_apply (z : Pt (Torus L)) (l l' : Link ℤ) (i : Dir) :
    (YMFlow.Lib.SUChart.tau L z l).1 i - (YMFlow.Lib.SUChart.tau L z l').1 i =
      ((l.1 i - l'.1 i : ℤ) : Torus L) := by
  rw [tau_fst_eq z l l']
  simp [proj]

theorem linkOfCube_tau {X : Finset (Link ℤ)} {l l' : Link ℤ} (hl : l ∈ X) (hl' : l' ∈ X)
    (z : Pt (Torus L)) :
    LinkOfCubeT (YMFlow.Lib.SUChart.tau L z l').1 (sdiam X + 1) (YMFlow.Lib.SUChart.tau L z l) := by
  refine ⟨⟨l.1 - l'.1, fun α => ?_, tau_fst_eq z l l'⟩, ⟨l.1 - l'.1 + unit l.2, fun α => ?_, ?_⟩⟩
  · have := abs_sub_le_sdiam hl hl' α
    push_cast; simp only [Pi.sub_apply]; linarith
  · have h1 := abs_sub_le_sdiam hl hl' α
    have h2 := YMFlow.Lib.Torus.natAbs_unit_le l.2 α
    have h3 : |(unit l.2 : Pt ℤ) α| ≤ 1 := by rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    linarith [abs_add_le (l.1 α - l'.1 α) ((unit l.2 : Pt ℤ) α)]
  · rw [Link.tgt, tau_fst_eq z l l', YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, add_assoc]
    rfl

theorem inCube_valMinAbs {X : Finset (Link ℤ)} {l l' : Link ℤ} (hl : l ∈ X) (hl' : l' ∈ X)
    (z : Pt (Torus L)) :
    InCube 0 (sdiam X + 1) (fun i => ((YMFlow.Lib.SUChart.tau L z l).1 i -
      (YMFlow.Lib.SUChart.tau L z l').1 i).valMinAbs) := by
  intro α
  have e := tau_sub_apply z l l' α
  simp only [Pi.zero_apply, sub_zero]
  rw [e, Int.abs_eq_natAbs]
  have h1 := YMFlow.Lib.Graphs.natAbs_valMinAbs_cast_le (n := (L : ℕ)) (l.1 α - l'.1 α)
  have h2 := abs_sub_le_sdiam hl hl' α
  rw [Int.abs_eq_natAbs] at h2
  have h2' : (l.1 α - l'.1 α).natAbs ≤ sdiam X := by exact_mod_cast h2
  have h4 : (ZMod.valMinAbs (((l.1 α - l'.1 α : ℤ)) : ZMod (L : ℕ))).natAbs ≤ sdiam X + 1 := by omega
  exact_mod_cast h4

theorem treeGauge_other (o y : Pt (Torus L)) (R : ℕ) (U : Field (Torus L) (SU N))
    (h : InCube 0 R (fun i => (y i - o i).valMinAbs)) :
    torusTreeGauge o R U y = pathProd U o (fun i => (y i - o i).valMinAbs) := by
  unfold torusTreeGauge
  exact if_pos h

/-- The tree gauge rooted at the smaller end point carries `U[x,y]` to `1`. -/
theorem exists_gauge {X : Finset (Link ℤ)} {l₀ l₁ : Link ℤ} (h₀ : l₀ ∈ X) (h₁ : l₁ ∈ X) (z : Pt (Torus L))
    (U : Field (Torus L) (SU N)) :
    ∃ o, (o = (YMFlow.Lib.SUChart.tau L z l₀).1 ∨ o = (YMFlow.Lib.SUChart.tau L z l₁).1) ∧
      torusTreeGauge o (sdiam X + 1) U (YMFlow.Lib.SUChart.tau L z l₀).1 *
        transportProd U (YMFlow.Lib.SUChart.tau L z l₀).1 (YMFlow.Lib.SUChart.tau L z l₁).1 =
      torusTreeGauge o (sdiam X + 1) U (YMFlow.Lib.SUChart.tau L z l₁).1 := by
  set x := (YMFlow.Lib.SUChart.tau L z l₀).1
  set y := (YMFlow.Lib.SUChart.tau L z l₁).1
  by_cases h : toLex (fun i => (x i).val) ≤ toLex (fun i => (y i).val)
  · refine ⟨x, Or.inl rfl, ?_⟩
    rw [Lib.Graphs.treeGauge_root, one_mul, treeGauge_other x y _ U (inCube_valMinAbs h₁ h₀ z), transportProd,
      if_pos h]
  · refine ⟨y, Or.inr rfl, ?_⟩
    rw [Lib.Graphs.treeGauge_root, treeGauge_other y x _ U (inCube_valMinAbs h₀ h₁ z), transportProd, if_neg h,
      mul_inv_cancel]

theorem pdist_tau_le {X : Finset (Link ℤ)} {l l' : Link ℤ} (hl : l ∈ X) (hl' : l' ∈ X) (z : Pt (Torus L)) :
    pdist (YMFlow.Lib.SUChart.tau L z l).1 (YMFlow.Lib.SUChart.tau L z l').1 ≤ sdiam X := by
  refine Finset.sup_le fun i _ => ?_
  refine (YMFlow.Lib.Misc.cabs_le_natAbs _ (l.1 i - l'.1 i) (tau_sub_apply z l l' i).symm).trans ?_
  have h2 := abs_sub_le_sdiam hl hl' i
  rw [Int.abs_eq_natAbs] at h2
  exact_mod_cast h2

theorem plaqVertDist_le {o x : Pt (Torus L)} {R D : ℕ} {p : Plaq (Torus L)}
    (hp : PlaqWithin (InCubeT o R) p) (ho : pdist x o ≤ D) : plaqVertDist x p ≤ D + R := by
  unfold plaqVertDist
  refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))).trans ((min_le_left _ _).trans ?_)
  obtain ⟨w, hw, hx⟩ := (hp 0).1
  rw [hx]
  refine (YMFlow.Lib.LatticeSym.pdist_triangle_Realise x o _).trans (add_le_add ho ?_)
  rw [YMFlow.Lib.LatticeSym.pdist_comm, add_comm]
  refine (YMFlow.Lib.OneStep.pdist_proj_add_le w o).trans (Finset.sup_le fun i _ => ?_)
  have := hw i
  rw [Int.abs_eq_natAbs] at this
  show (w i - 0).natAbs ≤ R
  rw [sub_zero]
  exact_mod_cast this

/-- The weighted plaquette sum `Σ_p e^{-c dist(x,p)} |U(p)|`. -/
@[expose] def plaqSum (c : ℝ) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) : ℝ :=
  ∑ p : Plaq (Torus L), Real.exp (-(c * (plaqVertDist x p : ℝ))) * absSU (hol U p)

theorem plaqSum_nonneg (c : ℝ) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) : 0 ≤ plaqSum c U x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Lib.Misc.absSU_nonneg' _)

theorem absSU_hol_le {c : ℝ} (hc : 0 ≤ c) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) {p : Plaq (Torus L)}
    {M : ℕ} (hM : plaqVertDist x p ≤ M) : absSU (hol U p) ≤ Real.exp (c * M) * plaqSum c U x := by
  have h1 : Real.exp (-(c * (plaqVertDist x p : ℝ))) * absSU (hol U p) ≤ plaqSum c U x :=
    Finset.single_le_sum (f := fun p => Real.exp (-(c * (plaqVertDist x p : ℝ))) * absSU (hol U p))
      (fun p _ => mul_nonneg (Real.exp_pos _).le (Lib.Misc.absSU_nonneg' _)) (Finset.mem_univ p)
  have h2 : Real.exp (c * (plaqVertDist x p : ℝ)) ≤ Real.exp (c * M) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hc)
  calc absSU (hol U p) = Real.exp (c * (plaqVertDist x p : ℝ)) *
        (Real.exp (-(c * (plaqVertDist x p : ℝ))) * absSU (hol U p)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * M) * plaqSum c U x :=
        mul_le_mul h2 h1 (mul_nonneg (Real.exp_pos _).le (Lib.Misc.absSU_nonneg' _)) (Real.exp_pos _).le

variable {c : ℝ} {Cj : ℕ → ℝ}

/-- The bound of a term `(z, X)` with `4(diam X + 1) < L` by the plaquettes near `x`. -/
theorem abs_term_le_good (hT : TreeGauge.TStmt N) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Cs * absSU V) (W : LocalTerms N c Cj)
    {X : Finset (Link ℤ)} (z : Pt (Torus L)) (U : Field (Torus L) (SU N)) {l₀ l₁ : Link ℤ} (h₀ : l₀ ∈ X)
    (h₁ : l₁ ∈ X) (hL : 4 * (sdiam X + 1) < (L : ℕ)) {c' : ℝ} (hc' : 0 ≤ c') {Y Y' : Lie N}
    (hY : ‖Y‖ ≤ 1) (hY' : ‖Y'‖ ≤ 1) :
    |wTerm W X z U (YMFlow.Lib.SUChart.tau L z l₀) (YMFlow.Lib.SUChart.tau L z l₁) Y Y'
        (transportProd U (YMFlow.Lib.SUChart.tau L z l₀).1 (YMFlow.Lib.SUChart.tau L z l₁).1)| ≤
      12 * (cNorm (W.a X) X 3).toReal * gD N ^ 3 * (Cs * (3 * ((sdiam X : ℝ) + 1) *
        (Real.exp (c' * (2 * sdiam X + 1)) * plaqSum c' U (YMFlow.Lib.SUChart.tau L z l₀).1))) := by
  obtain ⟨o, ho, hg⟩ := exists_gauge h₀ h₁ z U
  set x := (YMFlow.Lib.SUChart.tau L z l₀).1
  set δ := Real.exp (c' * (2 * sdiam X + 1)) * plaqSum c' U x
  have hδ0 : 0 ≤ δ := mul_nonneg (Real.exp_pos _).le (plaqSum_nonneg _ _ _)
  have hxo : pdist x o ≤ sdiam X := by
    rcases ho with rfl | rfl
    · rw [YMFlow.Lib.LatticeSym.pdist_self]; exact Nat.zero_le _
    · exact pdist_tau_le h₀ h₁ z
  have hδ : ∀ p : Plaq (Torus L), PlaqWithin (InCubeT o (sdiam X + 1)) p → absSU (hol U p) ≤ δ := by
    intro p hp
    refine (absSU_hol_le hc' U x (plaqVertDist_le hp hxo)).trans (le_of_eq ?_)
    simp only [δ]
    congr 2
    push_cast
    ring
  have hcube : ∀ l ∈ X, LinkOfCubeT o (sdiam X + 1) (YMFlow.Lib.SUChart.tau L z l) := by
    intro l hl
    rcases ho with rfl | rfl
    · exact linkOfCube_tau hl h₀ z
    · exact linkOfCube_tau hl h₁ z
  have hT' := ((hT L o (sdiam X + 1) (by omega) hL).2.2.2.2 U δ hδ).1
  refine abs_term_le_transfer W X z U _ _ _ hY hY' _ hg
    (mul_nonneg hCs (mul_nonneg (by positivity) hδ0)) fun l hl => ?_
  obtain ⟨A, hA1, hA2⟩ := hlog (gaugeAct (torusTreeGauge o (sdiam X + 1) U) U (YMFlow.Lib.SUChart.tau L z l))
  refine ⟨A, hA1.symm, hA2.trans (mul_le_mul_of_nonneg_left ?_ hCs)⟩
  have := hT' _ (hcube l hl)
  push_cast at this
  exact this

end YMFlow.M456.Proofs.LocalMatrix
