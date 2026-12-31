module

public import YMFlow.M1.Proofs.SmallFine.Cell
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10

/-!
# SmallFine, helper: the deterministic comparison of the gauge `g'` with the cube gauge (note:1511-1513)

With `W = g̃ U` the path product `ptree W x` from `by` to `x` is `g̃(by) ptree U x g̃(x)⁻¹` and is
bounded by the number of its links times the bound of the links of `W` inside `Ỹ`. The gauge of
Definition 6.6 is `g'(x) = g(y) ptree U x`, so for a link `f` from `x` to `x'`
`(g'U)_f = a P a'⁻¹` with `a = g(y) g̃(by)⁻¹`, `a' = g(y') g̃(by')⁻¹` and `P = ptree W x · W_f · (ptree W x')⁻¹`.
The bound is `|P| + |a a'⁻¹|`, and `|a a'⁻¹| ≤ |(gV)_e| + |g̃ V g̃⁻¹|_e` for the link `e` of `Y`
from `y` to `y'`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

/-- The properties of `|·|` of Statement 2.8 used here: product, conjugation, inverse. -/
def AbsAx (N : ℕ) : Prop :=
  (∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W) ∧
  (∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V) ∧ (∀ V : SU N, absSU V⁻¹ = absSU V)

/-- The points of the cube `Ỹ` (the corner cube of corner `bo - bM`, `M = R + R₀ + 2`, side `2bM + 1`). -/
def InCorner (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc)) (R R₀ : ℕ) (x : Pt (Torus Lf)) : Prop :=
  ∀ α, (x α - cornerPt h o R R₀ α).val < 2 * b * (R + R₀ + 2) + 1

theorem inCorner_cell (h : (Lf : ℕ) = b * Lc) {o : Pt (Torus Lc)} {R R₀ : ℕ}
    (hd : 2 * b * (R + R₀ + 2) + 1 ≤ (Lf : ℕ)) {x : Pt (Torus Lf)}
    (hx : InCubeT o R (cellBase b x : Pt (Torus Lc))) : InCorner h o R R₀ x := by
  intro α
  refine inCorner_of h hx hd x (fun α => ⟨cellOff b x α, ?_, ?_⟩) α
  · have h1 : 0 ≤ cellOff b x α := Int.natCast_nonneg _
    have h2 : cellOff b x α < b := by
      have := Nat.mod_lt (x α).val (Lib.Misc.b_pos h)
      show (((x α).val % b : ℕ) : ℤ) < b
      exact_mod_cast this
    rw [abs_of_nonneg h1]
    have : (b : ℤ) ≤ b * (R₀ + 2) := by nlinarith [(Lib.Misc.b_pos h : 0 < b)]
    linarith
  · have := congrFun (Lib.Taylor.coarse_add_cellOff h x) α
    simp only [Pi.add_apply] at this
    exact this.symm

/-- The bound of the path products inside a cell. -/
theorem absSU_ptree (hA : AbsAx N) (hN : 0 < N) (h : (Lf : ℕ) = b * Lc) (W : Field (Torus Lf) (SU N))
    (B : ℝ) (y : Pt (Torus Lc))
    (hW : ∀ x i, inTreeT b (x, i) → cellBase b x = y → absSU (W (x, i)) ≤ B) :
    ∀ x, cellBase b x = y → absSU (Lib.Taylor.ptree h W x) ≤ (∑ α, ((cellOff b x α : ℤ) : ℝ)) * B := by
  refine ptree_induct h (fun x => cellBase b x = y → absSU (Lib.Taylor.ptree h W x) ≤
    (∑ α, ((cellOff b x α : ℤ) : ℝ)) * B) (fun x hx _ => ?_) (fun x i hx ih hy => ?_)
  · rw [ptree_zero h W x hx, Lib.SUChart.absSU_one' hN]
    simp [hx]
  · have hx' := (Lib.Taylor.inTreeT_iff x i).1 hx
    have hcb := Lib.Taylor.cellBase_add_unit h x i hx'.1
    have e1 := ih (hcb.symm.trans hy)
    have e2 := hW x i hx (hcb.symm.trans hy)
    rw [Lib.Taylor.ptree_step h W x i hx]
    refine (hA.1 _ _).trans ?_
    rw [Lib.Taylor.cellOff_add_unit h x i hx'.1]
    have : ∑ α, (((cellOff b x + (unit i : Pt ℤ)) α : ℤ) : ℝ) =
        (∑ α, ((cellOff b x α : ℤ) : ℝ)) + 1 := by
      simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]
      congr 1
      simp [unit, Pi.single_apply]
    rw [this]
    nlinarith

theorem sum_cellOff_le (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) :
    (∑ α, ((cellOff b x α : ℤ) : ℝ)) ≤ 4 * b := by
  have hb := Lib.Misc.b_pos h
  have : ∀ α : Dir, ((cellOff b x α : ℤ) : ℝ) ≤ b := fun α => by
    have h1 : (x α).val % b ≤ b := (Nat.mod_lt _ hb).le
    have : cellOff b x α ≤ b := by
      show (((x α).val % b : ℕ) : ℤ) ≤ b
      exact_mod_cast h1
    exact_mod_cast this
  calc (∑ α, ((cellOff b x α : ℤ) : ℝ)) ≤ ∑ _α : Dir, (b : ℝ) := Finset.sum_le_sum fun α _ => this α
    _ = 4 * b := by simp

/-- The covariance of the path products under a gauge transformation. -/
theorem ptree_gauge (h : (Lf : ℕ) = b * Lc) (gt : Gauge (Torus Lf) N)
    (U : Field (Torus Lf) (SU N)) :
    ∀ x, Lib.Taylor.ptree h (gaugeAct gt U) x =
      gt (coarsePt h (cellBase b x : Pt (Torus Lc))) * Lib.Taylor.ptree h U x * (gt x)⁻¹ := by
  refine ptree_induct h _ (fun x hx => ?_) (fun x i hx ih => ?_)
  · have e := Lib.Taylor.coarse_add_cellOff h x
    have e' : coarsePt h (cellBase b x : Pt (Torus Lc)) = x := by
      funext α
      have := congrFun e α
      simp only [Pi.add_apply, hx, Pi.zero_apply, Int.cast_zero, add_zero] at this
      exact this
    rw [ptree_zero h _ x hx, ptree_zero h _ x hx, e']
    group
  · have hx' := (Lib.Taylor.inTreeT_iff x i).1 hx
    rw [Lib.Taylor.ptree_step h _ x i hx, Lib.Taylor.ptree_step h _ x i hx, Lib.Taylor.cellBase_add_unit h x i hx'.1, ih]
    simp only [gaugeAct, Link.tgt]
    group

theorem abs_conj3 (hA : AbsAx N) (a a' P : SU N) :
    absSU (a * P * a'⁻¹) ≤ absSU P + absSU (a * a'⁻¹) := by
  have e : a * P * a'⁻¹ = (a * P * a⁻¹) * (a * a'⁻¹) := by group
  rw [e]
  refine (hA.1 _ _).trans ?_
  rw [hA.2.1]

theorem abs_aa (hA : AbsAx N) (a a' Eg Et : SU N) (h : Eg = a * Et * a'⁻¹) :
    absSU (a * a'⁻¹) ≤ absSU Eg + absSU Et := by
  have e : a * a'⁻¹ = Eg * (a' * Et⁻¹ * a'⁻¹) := by rw [h]; group
  rw [e]
  refine (hA.1 _ _).trans ?_
  rw [hA.2.1, hA.2.2]

/-- **The comparison** (note:1511-1513): on `bY`, `|(g'U)_f| ≤ (8b+1)B₁ + B₂ + B₃`. -/
theorem det_bound (hA : AbsAx N) (hN : 0 < N) (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc))
    (R R₀ : ℕ) (hd : 2 * b * (R + R₀ + 2) + 1 ≤ (Lf : ℕ))
    (gc : Gauge (Torus Lc) N) (gt : Gauge (Torus Lf) N) (U : Field (Torus Lf) (SU N))
    (V : Field (Torus Lc) (SU N)) (B₁ B₂ B₃ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hW : ∀ f : Link (Torus Lf), InCorner h o R R₀ f.1 → InCorner h o R R₀ f.tgt →
      absSU (gaugeAct gt U f) ≤ B₁)
    (hVt : ∀ e : Link (Torus Lc), LinkOfCubeT o R e →
      absSU (gt (coarsePt h e.1) * V e * (gt (coarsePt h e.tgt))⁻¹) ≤ B₂)
    (hg : ∀ e : Link (Torus Lc), LinkOfCubeT o R e → absSU (gaugeAct gc V e) ≤ B₃) :
    ∀ f : Link (Torus Lf), LinkOfCellsT h o R f →
      absSU (gaugeAct (fun x => gc (cellBase b x) * Lib.Taylor.ptree h U x) U f) ≤
        (8 * b + 1) * B₁ + B₂ + B₃ := by
  rintro ⟨x, i⟩ ⟨hf1, hf2⟩
  have hf2' : InCellsT h o R (x + (unit i : Pt (Torus Lf))) := hf2
  set W := gaugeAct gt U with hWdef
  set y : Pt (Torus Lc) := cellBase b x with hy
  set y' : Pt (Torus Lc) := cellBase b (x + (unit i : Pt (Torus Lf))) with hy'
  have hyc : InCubeT o R y := inCube_cellBase h hf1
  have hyc' : InCubeT o R y' := inCube_cellBase h hf2'
  -- the bound of `P`
  have hbd : ∀ z : Pt (Torus Lf), InCubeT o R (cellBase b z : Pt (Torus Lc)) →
      absSU (Lib.Taylor.ptree h W z) ≤ 4 * b * B₁ := fun z hz => by
    refine (absSU_ptree hA hN h W B₁ (cellBase b z) (fun x₀ i₀ ht hcb => ?_) z rfl).trans ?_
    · have ht' := (Lib.Taylor.inTreeT_iff x₀ i₀).1 ht
      have hcb' := Lib.Taylor.cellBase_add_unit h x₀ i₀ ht'.1
      have hz0 : InCubeT o R (cellBase b x₀ : Pt (Torus Lc)) := hcb ▸ hz
      have hz1 : InCorner h o R R₀ (x₀ + (unit i₀ : Pt (Torus Lf))) :=
        inCorner_cell h hd (by rw [hcb']; exact hz0)
      exact hW (x₀, i₀) (inCorner_cell h hd hz0) hz1
    · exact mul_le_mul_of_nonneg_right (sum_cellOff_le h z) hB₁
  have hPx := hbd x hyc
  have hPx' := hbd _ hyc'
  have hWf : absSU (W (x, i)) ≤ B₁ := hW (x, i) (inCorner_cell h hd hyc) (inCorner_cell h hd hyc')
  set a : SU N := gc y * (gt (coarsePt h y))⁻¹ with ha
  set a' : SU N := gc y' * (gt (coarsePt h y'))⁻¹ with ha'
  set P : SU N := Lib.Taylor.ptree h W x * W (x, i) * (Lib.Taylor.ptree h W (x + (unit i : Pt (Torus Lf))))⁻¹ with hP
  have hid : gaugeAct (fun x => gc (cellBase b x) * Lib.Taylor.ptree h U x) U (x, i) = a * P * a'⁻¹ := by
    have e1 := ptree_gauge h gt U x
    have e2 := ptree_gauge h gt U (x + (unit i : Pt (Torus Lf)))
    simp only [ha, ha', hP, hWdef, gaugeAct, Link.tgt] at e1 e2 ⊢
    rw [e1, e2, ← hy, ← hy']
    group
  have hPb : absSU P ≤ (8 * b + 1) * B₁ := by
    have h1 := hA.1 (Lib.Taylor.ptree h W x * W (x, i)) (Lib.Taylor.ptree h W (x + (unit i : Pt (Torus Lf))))⁻¹
    have h2 := hA.1 (Lib.Taylor.ptree h W x) (W (x, i))
    rw [hA.2.2] at h1
    have : absSU P ≤ absSU (Lib.Taylor.ptree h W x) + absSU (W (x, i)) + absSU (Lib.Taylor.ptree h W (x + (unit i : Pt (Torus Lf)))) := by
      rw [hP]; linarith
    nlinarith
  rw [hid]
  refine (abs_conj3 hA a a' P).trans ?_
  rcases cellBase_unit_cases h x i with hc | hc
  · have : a * a'⁻¹ = 1 := by
      have : y' = y := hc
      rw [ha, ha', this]; group
    rw [this, Lib.SUChart.absSU_one' hN]
    linarith
  · have hy'e : y' = y + unit i := hc
    have hlink : LinkOfCubeT o R (y, i) := ⟨hyc, by
      show InCubeT o R (y + unit i); rw [← hy'e]; exact hyc'⟩
    have hty : Link.tgt ((y, i) : Link (Torus Lc)) = y' := by rw [hy'e]; rfl
    have h1 : absSU (gt (coarsePt h y) * V (y, i) * (gt (coarsePt h y'))⁻¹) ≤ B₂ := by
      have := hVt (y, i) hlink
      rwa [hty] at this
    have h2 := hg (y, i) hlink
    have := abs_aa hA a a' (gaugeAct gc V (y, i)) (gt (coarsePt h y) * V (y, i) * (gt (coarsePt h y'))⁻¹)
      (by simp only [ha, ha', gaugeAct, hty]; group)
    linarith [this]

end YMFlow.M1.SmallFine
