module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients
public import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Fold.BlockSupport

/-! Absolute kernel budgets for CentreMean (L1324–L1328, L1361). -/

public section

namespace SigmaModel.ExpCentreMean

open ObsTorus ObsFold PeriodQuotient
open scoped Matrix

def AbsBudget {I J : Type} (A : I → J → ℝ) (r c : ℝ) : Prop :=
  KernelLe (fun _ _ => 0) 0 A r c

theorem absBudget_of_weighted {I J : Type} {A : I → J → ℝ} {d : I → J → ℝ}
    {a r c : ℝ} (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a A r c) :
    AbsBudget A r c := by
  have hle (i : I) (j : J) : ‖A i j‖ ≤ Real.exp (a * d i j) * ‖A i j‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  unfold AbsBudget
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  exact ⟨fun i => ⟨(h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hle i),
    ((h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hle i)).tsum_le_tsum
      (hle i) (h.1 i).1 |>.trans (h.1 i).2⟩,
    fun j => ⟨(h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i j),
      ((h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i j)).tsum_le_tsum
        (fun i => hle i j) (h.2 j).1 |>.trans (h.2 j).2⟩⟩

theorem absBudget_mono {I J : Type} {A D : I → J → ℝ} {r c : ℝ}
    (h : AbsBudget A r c) (hle : ∀ i j, ‖D i j‖ ≤ ‖A i j‖) : AbsBudget D r c := by
  unfold AbsBudget at *
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at *
  exact ⟨fun i => ⟨(h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hle i),
    ((h.1 i).1.of_nonneg_of_le (fun _ => norm_nonneg _) (hle i)).tsum_le_tsum
      (hle i) (h.1 i).1 |>.trans (h.1 i).2⟩,
    fun j => ⟨(h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i j),
      ((h.2 j).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hle i j)).tsum_le_tsum
        (fun i => hle i j) (h.2 j).1 |>.trans (h.2 j).2⟩⟩

theorem absBudget_row {I J : Type} {A : I → J → ℝ} {r c : ℝ}
    (h : AbsBudget A r c) (i : I) :
    Summable (fun j => |A i j|) ∧ (∑' j, |A i j|) ≤ r := by
  simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.1 i

theorem absBudget_col {I J : Type} {A : I → J → ℝ} {r c : ℝ}
    (h : AbsBudget A r c) (j : J) :
    Summable (fun i => |A i j|) ∧ (∑' i, |A i j|) ≤ c := by
  simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using h.2 j

theorem sum_abs_le {I : Type} (S : Finset I) (f : I → ℝ) {C : ℝ}
    (h : Summable (fun i => |f i|) ∧ (∑' i, |f i|) ≤ C) :
    ∑ i ∈ S, |f i| ≤ C :=
  (h.1.sum_le_tsum S (fun _ _ => abs_nonneg _)).trans h.2

private theorem cut_root_bound {g : StepGrid} {O : StepOps Lattice Lattice} {s B : ℝ}
    (h : AbsBudget O.root B B) : AbsBudget (O.cut g s).root B B := by
  apply absBudget_mono h
  intro i j
  classical
  simp only [StepOps.cut]
  split_ifs <;> simp

private theorem cut_root_invariant {g : StepGrid} {O : StepOps Lattice Lattice} {s : ℝ}
    {ε : EdgeCoef} (h : O.root = edgeKer ε) (a : Lattice) (e f : EdgeOf Lattice) :
    (O.cut g s).root (a + e.1, e.2) (a + f.1, f.2) = (O.cut g s).root e f := by
  classical
  have hp (e : EdgeOf Lattice) :
      edgePlace (a + e.1, e.2) = 2 • a + edgePlace e := by
    funext i
    simp [edgePlace]
    ring
  simp [StepOps.cut, hp, placeDist, h, edgeKer]

private theorem avg_budget {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    AbsBudget g.avg 1 1 := by
  classical
  have hb (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hi : g.index k ≠ 0 := fun hz => hk ((ObsGrid.mem_block_iff_index hg.lawful k).mpr hz)
    simp [StepGrid.weight, StepGrid.rawWeight, hi]
  have hs : Summable (fun x => ‖g.weight x‖) :=
    summable_of_ne_finset_zero (s := g.block) fun k hk => by rw [hb k hk, norm_zero]
  have hr : (∑' x, ‖g.weight x‖) = 1 := by
    rw [tsum_eq_sum (s := g.block) (fun k hk => by rw [hb k hk, norm_zero])]
    simp only [Real.norm_eq_abs, fun x => abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg x)]
    rw [← Finset.sum_attach]
    exact ObsEnergy.grid_weight_sum hg
  unfold AbsBudget
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  constructor
  · intro Y
    let e : Lattice ≃ Lattice := Equiv.subRight (g.mat *ᵥ Y)
    simpa only [StepGrid.avg, Function.comp_def, e, Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) ((e.tsum_eq (fun x => ‖g.weight x‖)).trans hr).le
  · intro x
    have ho (Y : Lattice) (hY : Y ≠ g.index x) : ‖g.avg Y x‖ = 0 := by
      rw [avg_eq_zero_of_index_ne hg.lawful hY.symm, norm_zero]
    refine ⟨summable_of_ne_finset_zero (s := {g.index x}) (by simpa using ho), ?_⟩
    rw [tsum_eq_single (g.index x) ho, ← hr]
    exact hs.le_tsum _ (fun y _ => norm_nonneg (g.weight y))

private theorem fold_row_budget {I J I' J' : Type}
    {A : I → J → ℝ} {r c : ℝ} (h : AbsBudget A r c) (l : I' → I) (p : J → J') :
    ∀ (i : I') (S : Finset J'), ∑ j ∈ S, |foldKernel l p A i j| ≤ r := by
  intro i S
  let b (j : J) := |A (l i) j|
  have hb := absBudget_row h (l i)
  let e := Equiv.sigmaFiberEquiv p
  have he := e.summable_iff.mpr hb.1
  have hle (j : J') : |foldKernel l p A i j| ≤ ∑' v : {v : J // p v = j}, b v :=
    by
      change ‖∑' v : {v : J // p v = j}, A (l i) v‖ ≤ _
      apply norm_tsum_le_tsum_norm
      simpa only [Real.norm_eq_abs, Function.comp_def] using hb.1.subtype (fun v => p v = j)
  calc
    _ ≤ ∑ j ∈ S, ∑' v : {v : J // p v = j}, b v := Finset.sum_le_sum fun j _ => hle j
    _ ≤ ∑' j, ∑' v : {v : J // p v = j}, b v :=
      he.sigma.sum_le_tsum S (fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
    _ = ∑' j, b j := he.tsum_sigma.symm.trans (e.tsum_eq b)
    _ ≤ r := hb.2

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Uniform absolute row/column sums of the scalar affine field coefficients. -/
structure KernelBudgets (B : ℝ) : Prop where
  row : ∀ h (S : Finset G), ∑ x ∈ S, |X.rowK h x| ≤ B
  col : ∀ x (S : Finset (RowOf G ⊕ G')), ∑ h ∈ S, |X.rowK h x| ≤ B
  root : ∀ e (S : Finset (EdgeOf G)), ∑ f ∈ S, |X.ker.root e f| ≤ B
  root' : ∀ e (S : Finset (EdgeOf G')), ∑ f ∈ S, |X.ker.root' e f| ≤ B
  isoM : ∀ h (S : Finset (RowOf G')), ∑ r ∈ S, |X.ker.isoM h r| ≤ B

private theorem root_budget {g : StepGrid} {O : StepOps Lattice Lattice} {s c B : ℝ}
    {ε : EdgeCoef} {T : Periods G} (hc : 0 ≤ c) (h : O.root = edgeKer ε)
    (hb : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1 - f.1)) c O.root B B) :
    AbsBudget (foldKernel (fun e : EdgeOf G => (T.lift e.1, e.2))
      (fun e : EdgeOf Lattice => (T.proj e.1, e.2)) (O.cut g s).root) B B := by
  let Q := coarseSites T
  change AbsBudget (Q.edges.fold Q.edges (O.cut g s).root) B B
  exact Q.edges.fold_bound Q.edges (d' := fun _ _ => 0) (by norm_num)
    (fun a e f => cut_root_invariant h a e f) (fun _ _ => le_rfl)
    (cut_root_bound (absBudget_of_weighted hc (fun _ _ => euclNorm_nonneg _) hb))

private theorem row_budget {B : ℝ} (hB : 0 ≤ B) (_hc₀ : 0 ≤ X.S.c₀) (hc₁ : X.S.c₀ ≤ 1)
    (h : AbsBudget X.ker.root B B) :
    AbsBudget (rowKer X.T.step X.S.c₀ X.ker.root) (4 * (1+B)) (4*(1+B)) := by
  have hg : AbsBudget (gradKer X.T.step) 2 4 := by
    simpa only [AbsBudget, Bg.KernelBound, zero_mul, Real.exp_zero, one_mul, mul_one] using
      (ObsEnergy.grad_bound X.T (a := 0) le_rfl)
  have hprod := (Bg.KernelProduct.proof (EdgeOf G) (EdgeOf G) G ℝ
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0 X.ker.root (gradKer X.T.step)
    B B 2 4 le_rfl hB hB (by norm_num) (by norm_num) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ _ => by norm_num) h hg).2
  have hs : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₁
  have htag (i : Fin 2) : AbsBudget (fun e x =>
      rowKer X.T.step X.S.c₀ X.ker.root (i,e) x) (2*(1+B))
      (if i = 0 then 4 else 4*B) := by
    by_cases hi : i = 0
    · simp only [rowKer, hi, ite_true]
      exact ObsEnergy.kernel_mono (ObsEnergy.kernel_scale (Real.sqrt_nonneg _) hg)
        (by linarith) (by linarith)
    · simp only [rowKer, hi, ite_false]
      exact ObsEnergy.kernel_mono hprod (by linarith) (by ring_nf; exact le_rfl)
  unfold AbsBudget at htag ⊢
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at htag ⊢
  constructor
  · intro r
    exact ⟨((htag r.1).1 r.2).1, ((htag r.1).1 r.2).2.trans (by linarith)⟩
  · intro x
    have hsum : Summable (fun p : Fin 2 × EdgeOf G =>
        ‖rowKer X.T.step X.S.c₀ X.ker.root p x‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun i => ((htag i).2 x).1, Summable.of_finite⟩
    refine ⟨hsum, ?_⟩
    rw [hsum.tsum_prod, tsum_fintype]
    refine (Finset.sum_le_sum fun i _ => ((htag i).2 x).2).trans ?_
    rw [Fin.sum_univ_two]
    norm_num
    ring_nf
    exact le_rfl

private theorem full_row_budget {A : ℕ → ℝ} {B : ℝ} (hg' : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hrow : AbsBudget (rowKer X.T.step X.S.c₀ X.ker.root) (4*(1+B)) (4*(1+B))) :
    AbsBudget X.rowK (max (4*(1+B)) 1) (4*(1+B)+1) := by
  have hg := hg'.lawful
  let P := fineSites X.T X.T' hg hc
  let Q := coarseSites X.T'
  have ha : X.ker.avg = Q.fold P X.g.avg := by
    change foldKernel X.T'.lift X.T.proj X.O.avg = _
    rw [havg]
    rfl
  have hA : AbsBudget X.ker.avg 1 1 := by
    rw [ha]
    refine Q.fold_bound P (d' := fun _ _ => 0) (by norm_num) ?_ (fun _ _ => le_rfl)
      (avg_budget hg')
    intro a Y x
    change X.g.avg (a.val + Y) (X.g.mat *ᵥ a.val + x) = X.g.avg Y x
    simp [StepGrid.avg, Matrix.mulVec_add]
  have hneg : AbsBudget (fun Y x => -X.ker.avg Y x) 1 1 :=
    absBudget_mono hA (by simp)
  unfold AbsBudget at hrow hneg ⊢
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hrow hneg ⊢
  constructor
  · intro h
    cases h with
    | inl r => exact ⟨(hrow.1 r).1, (hrow.1 r).2.trans (le_max_left _ _)⟩
    | inr Y => exact ⟨(hneg.1 Y).1, (hneg.1 Y).2.trans (le_max_right _ _)⟩
  · intro x
    let f : RowOf G ⊕ G' → ℝ := Sum.elim
      (fun r => ‖rowKer X.T.step X.S.c₀ X.ker.root r x‖) (fun Y => ‖-X.ker.avg Y x‖)
    have he : (fun h => ‖X.rowK h x‖) = f := by
      funext h
      cases h <;> rfl
    rw [he]
    have a : Summable (f ∘ Sum.inl) := (hrow.2 x).1
    have b : Summable (f ∘ Sum.inr) := (hneg.2 x).1
    exact ⟨a.sum f b, (a.tsum_sum b).le.trans (add_le_add (hrow.2 x).2 (hneg.2 x).2)⟩

private theorem isoM_row_budget {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hside : (1 : ℝ) ≤ X.g.side) (hb : X.O.IsBounded X.g c B)
    (h : RowOf G ⊕ G') (S : Finset (RowOf G')) :
    ∑ r ∈ S, |X.ker.isoM h r| ≤ B := by
  cases h with
  | inl r =>
    have hb := absBudget_of_weighted hc (fun ρ v =>
      div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hb.isoM_fine
    have hcut : AbsBudget (fun ρ v => X.cutO.isoM (Sum.inl ρ) v) (B / X.g.side)
        (B * X.g.side) := by
      apply absBudget_mono hb
      intro i j
      classical
      simp only [StepData.cutO, StepOps.cut]
      split_ifs <;> simp
    refine (fold_row_budget hcut (fun r : RowOf G => (r.1,X.T.lift r.2.1,r.2.2))
      (fun r : RowOf Lattice => (r.1,X.T'.proj r.2.1,r.2.2)) r S).trans ?_
    exact div_le_self hB hside
  | inr Y =>
    have hb := absBudget_of_weighted hc (fun _ _ => euclNorm_nonneg _)
      hb.isoM_coarse
    have hcut : AbsBudget (fun Y v => X.cutO.isoM (Sum.inr Y) v) B B := by
      apply absBudget_mono hb
      intro i j
      classical
      simp only [StepData.cutO, StepOps.cut]
      split_ifs <;> simp
    exact (fold_row_budget hcut X.T'.lift
      (fun r : RowOf Lattice => (r.1,X.T'.proj r.2.1,r.2.2)) Y S)

theorem kernelBudgets {Cl : StepClass} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (hCl : Cl.IsValid) (hO : X.O.IsRegularStep X.g Cl.A Cl.F Cl.c₀
      Cl.c Cl.B κ C ε ε') (hc₀ : X.S.c₀ = Cl.c₀)
    (hc : X.T.IsCoarse X.g X.T') :
    KernelBudgets X (5 + 4 * (1 + Cl.B)) := by
  have hg := hO.grid.lawful
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hroot : AbsBudget X.ker.root Cl.B Cl.B :=
    root_budget (T := X.T) (g := X.g) (s := cutRange X.M)
      hCl.c_pos.le hO.step.2.2.2.1 hO.bounded.root
  have hr' : AbsBudget (X.cutO.root') Cl.B Cl.B := by
    apply absBudget_mono (absBudget_of_weighted hCl.c_pos.le (fun _ _ => euclNorm_nonneg _)
      hO.bounded.root')
    intro i j
    classical
    simp only [StepData.cutO, StepOps.cut]
    split_ifs <;> simp
  have hh₀ : 0 ≤ X.S.c₀ := by rw [hc₀]; linarith [hCl.d_lt, hCl.d_pos]
  have hh₁ : X.S.c₀ ≤ 1 := hc₀.symm ▸ hCl.c₀_lt.le
  have hrow := row_budget X hCl.B_pos.le hh₀ hh₁ hroot
  have hfull' := full_row_budget X hO.grid hc hO.step.2.2.1 hrow
  have hb := hCl.B_pos
  refine ⟨fun h S => (sum_abs_le S _ (absBudget_row hfull' h)).trans
      (max_le (by linarith) (by linarith)),
    fun x S => (sum_abs_le S _ (absBudget_col hfull' x)).trans (by linarith),
    fun e S => (sum_abs_le S _ (absBudget_row hroot e)).trans (by linarith),
    fun e S => (fold_row_budget hr' (fun e : EdgeOf G' => (X.T'.lift e.1,e.2))
      (fun e : EdgeOf Lattice => (X.T'.proj e.1,e.2)) e S).trans (by linarith),
    fun h S => (isoM_row_budget X hCl.c_pos.le hb.le hside hO.bounded h S).trans (by linarith)⟩

end SigmaModel.ExpCentreMean
