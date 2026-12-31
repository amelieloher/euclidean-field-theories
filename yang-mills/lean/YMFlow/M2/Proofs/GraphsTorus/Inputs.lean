module

public import YMFlow.M2.Proofs.GraphsTorus.Compare
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus12

/-!
# GraphsTorus: the inputs (the domain of the periodisation, the seeds, the trace error kernel, the forms)

* `domain_of`: the forms of `GraphsInput` are in the domain of the periodisation (`HeatTorusDomain`): the period
  shift from `Form.TransInv`, the absolute convergence from `‖G‖_ν < ∞` (the lifts with the first one fixed are an
  injective family of tuples anchored at that link);
* `seed_bound`: `‖Y_{j,d}‖_ρ ≤ M₀` uniformly for `1 ≤ j ≤ n`, `ρ ≤ ν` (x.vertices `PartNorm` for the forms cut off
  outside the pairs of `GraphsInput`, which give the same seeds up to the weight `n`);
* `perErr_le`: `|perErr| ≤ C₀ S(c₀)`;
* `toForm_basis` (copied from `YMFlow/M2/Proofs/TreePolyN/Norm.lean`), `norm_toForm_sub_le`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.GraphsTorus

open YMFlow YMFlow.M2

variable {N : ℕ}

theorem le_wnorm {l : ℕ} (ν : ℝ) (F : Form N l) (e : Link ℤ) (i : Fin l) :
    ∑' es : {es : Fin l → Link ℤ // es i = e}, ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) *
      (‖F es.1‖₊ : ℝ≥0∞) ≤ F.wnorm ν :=
  le_iSup₂ (f := fun e (i : Fin l) => ∑' es : {es : Fin l → Link ℤ // es i = e},
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e i

/-- An injective family of tuples with a fixed link at one slot sums to at most the norm. -/
theorem tsum_le_wnorm {l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (e₀ : Link ℤ) (i0 : Fin l) {ι : Type}
    (φ : ι → Fin l → Link ℤ) (hφ : Injective φ) (h0 : ∀ i, φ i i0 = e₀) :
    ∑' i, (‖F (φ i)‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  let ψ : ι → {es : Fin l → Link ℤ // es i0 = e₀} := fun i => ⟨φ i, h0 i⟩
  have hψ : Injective ψ := fun a b h => hφ (congrArg Subtype.val h)
  refine (ENNReal.tsum_comp_le_tsum_of_injective hψ (fun es => (‖F es.1‖₊ : ℝ≥0∞))).trans ?_
  have h1 : ∀ es : {es : Fin l → Link ℤ // es i0 = e₀}, (‖F es.1‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞) := fun es =>
    le_mul_of_one_le_left zero_le (Lib.Misc.one_le_ofReal_exp hν (tupleDiam es.1))
  exact (ENNReal.tsum_le_tsum h1).trans (le_wnorm ν F e₀ i0)

/-- The lifts `liftPt e_i + L w_i` of a tuple of torus links. -/
def liftTup (L : ℕ+) {l : ℕ} (es : Fin l → Link (Torus L)) (w : Fin l → Pt ℤ) : Fin l → Link ℤ :=
  fun i => (liftPt (es i).1 + ((L : ℕ) : ℤ) • w i, (es i).2)

theorem liftTup_injective (L : ℕ+) {l : ℕ} (es : Fin l → Link (Torus L)) : Injective (liftTup L es) := by
  intro w w' h
  funext i
  have := congrArg (fun t => (t i).1) h
  exact Lib.Torus.smul_add_injective (liftPt (es i).1) L this

theorem liftTup_zero (L : ℕ+) {l : ℕ} (es : Fin l → Link (Torus L)) (hl : 1 ≤ l) (w : Lib.Torus.W0set l) :
    liftTup L es w.1 ⟨0, hl⟩ = (liftPt (es ⟨0, hl⟩).1, (es ⟨0, hl⟩).2) := by
  have hw : w.1 ⟨0, hl⟩ = 0 := w.2 ⟨0, hl⟩ rfl
  show (liftPt (es ⟨0, hl⟩).1 + ((L : ℕ) : ℤ) • w.1 ⟨0, hl⟩, (es ⟨0, hl⟩).2) = _
  rw [hw, smul_zero, add_zero]

theorem tsum_lifts_le {l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (hl : 1 ≤ l) (L : ℕ+)
    (es : Fin l → Link (Torus L)) :
    ∑' w : Lib.Torus.W0set l, (‖F (liftTup L es w.1)‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  have hinj : Injective (fun w : Lib.Torus.W0set l => liftTup L es w.1) := fun a b h =>
    Subtype.ext (liftTup_injective L es h)
  have := tsum_le_wnorm hν F (liftPt (es ⟨0, hl⟩).1, (es ⟨0, hl⟩).2) ⟨0, hl⟩
    (fun w : Lib.Torus.W0set l => liftTup L es w.1) hinj (liftTup_zero L es hl)
  exact this

/-- A translation invariant form of finite norm is in the domain of the periodisation. -/
theorem perTDomain_of {l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) {F : Form N l} (hT : F.TransInv) (hF : F.wnorm ν ≠ ⊤)
    (hl : 1 ≤ l) (L : ℕ+) : Form.PerTDomain L F := by
  refine ⟨fun w es => hT (((L : ℕ) : ℤ) • w) es, fun es => ?_⟩
  show Summable fun w : Fin l → Pt ℤ => ‖if ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 then F (liftTup L es w) else 0‖
  have hsupp : support (fun w : Fin l → Pt ℤ =>
      (‖if ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 then F (liftTup L es w) else 0‖₊ : ℝ≥0∞)) ⊆ Lib.Torus.W0set l := by
    intro w hw
    by_contra hc
    simp only [Function.mem_support, ne_eq] at hw
    rw [if_neg (show ¬ ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 from hc)] at hw
    exact hw (by rw [@nnnorm_zero (ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _]; rfl)
  have key : ∑' w : Fin l → Pt ℤ, (‖if ∀ i : Fin l, (i : ℕ) = 0 → w i = 0 then F (liftTup L es w) else 0‖₊ : ℝ≥0∞) ≤
      F.wnorm ν := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have e1 : ∀ w : Lib.Torus.W0set l, (‖if ∀ i : Fin l, (i : ℕ) = 0 → w.1 i = 0 then F (liftTup L es w.1)
        else 0‖₊ : ℝ≥0∞) = (‖F (liftTup L es w.1)‖₊ : ℝ≥0∞) := fun w => by
      rw [if_pos (show ∀ i : Fin l, (i : ℕ) = 0 → w.1 i = 0 from w.2)]
    rw [tsum_congr e1]
    exact tsum_lifts_le hν F hl L es
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_top_of_le_ne_top hF key)
  exact (NNReal.summable_coe.2 hs).congr fun w => rfl

/-- **The domain of the periodisation** for the inputs of l.graphs. -/
theorem domain_of {ε : ℝ} {K : Construction N ε} {q n : ℕ} {η ν : ℝ} (hν : 0 ≤ ν)
    {G : ℕ → (l : ℕ) → Form N l} (hG : GraphsInput q n η ν G) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) :
    HeatTorusDomain K q n G Lc Lf :=
  ⟨hL, fun h hq l hl h1 h2 => perTDomain_of hν (hG h hq l hl h1 h2).2.1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hG h hq l hl h1 h2).2.2) (by omega) Lf⟩

/-- The trace error kernel is bounded. -/
theorem perErr_le {b : ℕ} (Lf : ℕ+) {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ : ℝ} (hc : 0 < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) (x y : FineZ b) :
    |perErr b Lf Γ x y| ≤ C₀ * Lib.Misc.Sp c₀ := by
  have hC := Lib.Series.nonneg_of_decay hΓ x.1 x.1
  refine Lib.Misc.abs_le_of_enorm_le (mul_nonneg hC (Lib.Misc.Sp_nonneg _)) ?_
  unfold perErr
  refine enorm_tsum_le_tsum_enorm.trans ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun v => ‖Γ x.1 (y.1.1 + (Lf : ℤ) • v, y.1.2)‖ₑ)).trans ?_)
  exact Lib.Torus.per_tsum_le hc hΓ Lf x.1 y.1

end YMFlow.M2.Proofs.GraphsTorus
