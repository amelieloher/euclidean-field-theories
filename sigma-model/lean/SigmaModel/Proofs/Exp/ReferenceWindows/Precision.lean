module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# The reference precision for FreeReferenceWindows and VolumeBookkeeping
L1425–L1427 use the precision formed from the truncated rows of L1206–L1208 and L1237–L1241.
-/

public section

open scoped Matrix

namespace SigmaModel.ExpReferenceWindows

open ObsTorus ObsFold PeriodQuotient

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem cut_root_abs {g : StepGrid} {O : StepOps Lattice Lattice} {s : ℝ}
    (h : AbsBound O.root) : AbsBound (O.cut g s).root := by
  obtain ⟨R, C, hR₀, hC₀, hR, hC⟩ := h
  simp only [zero_mul, Real.exp_zero, one_mul] at hR hC
  have hle (e f : EdgeOf Lattice) : ‖(O.cut g s).root e f‖ ≤ ‖O.root e f‖ := by
    classical
    simp only [StepOps.cut]
    split_ifs <;> simp
  have dominate {I : Type} {a b : I → ℝ} {t : ℝ} (hab : ∀ i, ‖a i‖ ≤ ‖b i‖)
      (hb : Summable (fun i => ‖b i‖) ∧ (∑' i, ‖b i‖) ≤ t) :
      Summable (fun i => ‖a i‖) ∧ (∑' i, ‖a i‖) ≤ t := by
    have ha := hb.1.of_nonneg_of_le (fun _ => norm_nonneg _) hab
    exact ⟨ha, (ha.tsum_le_tsum hab hb.1).trans hb.2⟩
  refine ⟨R, C, hR₀, hC₀, ?_, ?_⟩
  · simpa only [zero_mul, Real.exp_zero, one_mul] using fun e => dominate (hle e) (hR e)
  · simpa only [zero_mul, Real.exp_zero, one_mul] using
      fun f => dominate (fun e => hle e f) (hC f)

private theorem root_translate {g : StepGrid} {O : StepOps Lattice Lattice} {s : ℝ}
    {ε : EdgeCoef} (h : O.root = edgeKer ε) (a : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root (a + e.1, e.2) (a + f.1, f.2) = (O.cut g s).root e f := by
  classical
  have hp (e : EdgeOf Lattice) :
      edgePlace (a + e.1, e.2) = 2 • a + edgePlace e := by
    funext i
    simp [edgePlace]
    ring
  simp [StepOps.cut, hp, placeDist, h, edgeKer]

private theorem fold_id_entry {U V : Type} (A : U → V → ℝ) (x : U) (y : V) :
    foldKernel id id A x y = A x y := by
  classical
  unfold foldKernel
  rw [tsum_eq_single (⟨y, rfl⟩ : {z : V // id z = y})]
  · rfl
  · intro z hz
    exact (hz (Subtype.ext z.property)).elim

/-- Folding a step onto the plane leaves its precision unchanged. -/
theorem plane_gram (O : StepOps Lattice Lattice) (c₀ : ℝ) :
    (O.fold Periods.plane Periods.plane).gram Periods.plane.step c₀ =
      O.gram unitStep c₀ := by
  have ha : (O.fold Periods.plane Periods.plane).avg = O.avg := by
    funext x y
    exact fold_id_entry O.avg x y
  have hr : (O.fold Periods.plane Periods.plane).root = O.root := by
    funext e f
    change foldKernel id id O.root e f = O.root e f
    exact fold_id_entry _ _ _
  funext x y
  rw [StepOps.gram, StepOps.gram, ha, hr]
  rfl

private theorem fold_gramTerm {Γ U V X Y : Type} [AddGroup Γ]
    (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V) {A : Y → X → ℝ}
    (hA : AbsBound A) (hi : Q.Invariant P A) :
    P.fold P (kerMul (kerT A) A) = kerMul (kerT (Q.fold P A)) (Q.fold P A) := by
  rw [P.fold_mul Q P hA.transpose hA hi, Q.fold_transpose P hi]

/-- The torus precision is the fold of the precision made from the truncated plane rows. -/
theorem fold_cut_gram (T : Periods G) (T' : Periods G') {g : StepGrid}
    (hg : g.IsLawful) (hc : Periods.IsCoarse g T T') {O : StepOps Lattice Lattice}
    {s c₀ : ℝ} {ε : EdgeCoef} (hroot : O.root = edgeKer ε) (ha : O.avg = g.avg)
    (hA : AbsBound O.root) :
    (fineSites T T' hg hc).fold (fineSites T T' hg hc) ((O.cut g s).gram unitStep c₀) =
      ((O.cut g s).fold T T').gram T.step c₀ := by
  let P := fineSites T T' hg hc
  let Q := coarseSites T'
  let A := (O.cut g s).avg
  let D := rowKer unitStep c₀ (O.cut g s).root
  have hrootA := cut_root_abs (g := g) (s := s) hA
  have hd := row_abs c₀ hrootA
  have haa : A = g.avg := ha
  have hab : AbsBound A := haa ▸ avg_abs_lawful hg
  have hs (a : T'.proj.ker) (x : Lattice) : P.shift a x = g.mat *ᵥ a.val + x := rfl
  have hri : P.edges.Invariant P.edges (O.cut g s).root :=
    fun a e f => root_translate hroot (g.mat *ᵥ a.val) e f
  have hdi : P.rows.Invariant P D :=
    row_invariant P hri (grad_invariant P ((gridMap g).comp T'.proj.ker.subtype) hs)
  have hai : Q.Invariant P A := by
    intro a Y x
    rw [haa]
    change g.avg (a.val + Y) (g.mat *ᵥ a.val + x) = g.avg Y x
    simp [StepGrid.avg, Matrix.mulVec_add]
  have hdf : P.rows.fold P D = rowKer T.step c₀ ((O.cut g s).fold T T').root :=
    fold_row P T rfl c₀ hrootA (grad_invariant P ((gridMap g).comp T'.proj.ker.subtype) hs)
  change P.fold P (fun x z => kerMul (kerT D) D x z + kerMul (kerT A) A x z) = _
  rw [P.fold_add P (hd.transpose.mul hd).2 (hab.transpose.mul hab).2,
    fold_gramTerm P P.rows hd hdi, fold_gramTerm P Q hab hai, hdf]
  rfl

private theorem row_translate {g : StepGrid} {O : StepOps Lattice Lattice} {s c₀ : ℝ}
    {ε : EdgeCoef} (h : O.root = edgeKer ε) (a : Lattice) (r : RowOf Lattice) (x : Lattice) :
    rowKer unitStep c₀ (O.cut g s).root (r.1, (a + r.2.1, r.2.2)) (a + x) =
      rowKer unitStep c₀ (O.cut g s).root r x := by
  have hgrad (e : EdgeOf Lattice) :
      gradKer unitStep (a + e.1, e.2) (a + x) = gradKer unitStep e x := by
    classical
    by_cases h₁ : x = e.1 + unitStep e.2 <;> by_cases h₂ : x = e.1 <;>
      simp [gradKer, add_assoc, h₁, h₂]
  simp only [rowKer]
  split_ifs
  · rw [hgrad]
  · unfold kerMul
    rw [← ((Equiv.addLeft a).prodCongr (Equiv.refl (Fin 2))).tsum_eq]
    exact tsum_congr fun e => congrArg₂ (· * ·) (root_translate h a r.2 e) (hgrad e)

/-- Moving both sites by a whole block preserves the plane precision. -/
theorem cut_gram_translate {g : StepGrid} {O : StepOps Lattice Lattice} {s c₀ : ℝ}
    {ε : EdgeCoef} (hroot : O.root = edgeKer ε) (ha : O.avg = g.avg) (Y x z : Lattice) :
    (O.cut g s).gram unitStep c₀ (x + g.mat *ᵥ Y) (z + g.mat *ᵥ Y) =
      (O.cut g s).gram unitStep c₀ x z := by
  let a := g.mat *ᵥ Y
  have hD : (∑' r, rowKer unitStep c₀ (O.cut g s).root r (x + a) *
      rowKer unitStep c₀ (O.cut g s).root r (z + a)) =
      ∑' r, rowKer unitStep c₀ (O.cut g s).root r x *
        rowKer unitStep c₀ (O.cut g s).root r z := by
    let e := (Equiv.refl (Fin 2)).prodCongr
      ((Equiv.addLeft a).prodCongr (Equiv.refl (Fin 2)))
    rw [← e.tsum_eq]
    refine tsum_congr fun r => ?_
    simpa [e, Equiv.addLeft, Prod.map, add_comm a x, add_comm a z] using
      congrArg₂ (· * ·) (row_translate hroot a r x) (row_translate hroot a r z)
  have hQ : (∑' W, (O.cut g s).avg W (x + a) * (O.cut g s).avg W (z + a)) =
      ∑' W, (O.cut g s).avg W x * (O.cut g s).avg W z := by
    rw [← (Equiv.addRight Y).tsum_eq]
    exact tsum_congr fun W => by
      simp [Equiv.addRight, a, StepOps.cut, ha, StepGrid.avg, Matrix.mulVec_add]
  exact congrArg₂ (· + ·) hD hQ

end SigmaModel.ExpReferenceWindows
