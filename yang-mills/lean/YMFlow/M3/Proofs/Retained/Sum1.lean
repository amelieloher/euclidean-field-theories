module

public import YMFlow.M3.Proofs.Retained.Cls3
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Ward.XQ1

/-!
# x.retained, stage C1: sums over all labels as traces and pairings

The families of the statement are summed over all their labels at once. `cxv`: a contraction against a vector; `trcx`: the trace against a
contraction; `nestA`: two blocks joined by a line; `loop4`: a cycle with two vertices.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow.Lib.Ward VX

variable {ι κ α β γ δ : Type}

theorem sm_ll {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} (hw : IsWt w) (hv : IsWt v) (hz : IsWt z)
    {A : α → β → T3} {B : β → γ → T3} (hA : LL w v A) (hB : LL v z B) (p : α) (q : γ) : Sm fun r => A p r * B r q :=
  Sm.of_le (nn_gg_ll hw hv hz (hA.gg hw hv) hB p q) fun _ => n3_mul_le _ _

/-- A change of the labels of a sum. -/
theorem via (e : ι ≃ κ) {t : ι → T3} {g : κ → T3} (h : Sm t) (q : ∀ i, t i = g (e i)) : Sm g ∧ ∑' i, t i = ∑' k, g k := by
  refine ⟨sm_eq (h.comp_inj e.symm.injective) fun k => ?_, (tsum_congr q).trans (e.tsum_eq g)⟩
  rw [q, e.apply_symm_apply]

theorem mulL {f : ι → T3} (h : Sm f) (c : T3) : ∑' i, c * f i = c * ∑' i, f i := h.summable.tsum_mul_left c

theorem mulR {f : ι → T3} (h : Sm f) (c : T3) : ∑' i, f i * c = (∑' i, f i) * c := h.summable.tsum_mul_right c

section
variable {ω : ι → ℝ} {w : α → ℝ} {u : β → ℝ} (hω : IsWt ω) (hw : IsWt w) (hu : IsWt u) {x : ι → T3} (hx : Vd ω x)

include hω hw hu hx

/-- A contraction against a vector. -/
theorem cxv {X : ι → α → β → T3} (hX : UD ω w u X) {y : α → T3} (hy : Vd w y) (b : β) :
    Sm (fun q : ι × α => x q.1 * (y q.2 * X q.1 q.2 b)) ∧
      ∑' q : ι × α, x q.1 * (y q.2 * X q.1 q.2 b) = ∑' a, cx x X a b * y a := by
  have h := cx_sm_left hω hw hu hx hX hy.vg b
  refine ⟨h, ?_⟩
  rw [h.tsum_prod, h.tsum_comm (f := fun q : ι × α => x q.1 * (y q.2 * X q.1 q.2 b))]
  refine tsum_congr fun a => ?_
  unfold cx
  rw [← mulR (cx_sm hω hx hX a b)]
  exact tsum_congr fun i => by ring

theorem trcx_sm {X : ι → β → α → T3} (hX : UD ω u w X) {P : α → β → T3} (hP : GG w u P) :
    Sm fun p : ι × α × β => x p.1 * (P p.2.1 p.2.2 * X p.1 p.2.2 p.2.1) := by
  have h1 : IsWt fun _ : Unit => (1 : ℝ) := ⟨fun _ => le_rfl, Summable.of_finite⟩
  have hX' : UD ω (fun q : α × β => w q.1 * u q.2) (fun _ : Unit => (1 : ℝ)) fun i q _ => X i q.2 q.1 := fun K => by
    obtain ⟨m, C, hC, h⟩ := hX K
    refine ⟨m, C, hC, fun i q _ => ?_⟩
    have e : ((w q.1 * u q.2) ^ K * 1 ^ K) = u q.2 ^ K * w q.1 ^ K := by rw [one_pow, mul_one, mul_pow, mul_comm]
    rw [e]; exact h i q.2 q.1
  have hP' : Vg (fun q : α × β => w q.1 * u q.2) fun q => P q.1 q.2 := by
    obtain ⟨K, C, hC, h⟩ := hP
    refine ⟨K, C, hC, fun q => ?_⟩
    rw [mul_pow]; exact h q.1 q.2
  exact cx_sm_left (X := fun i (q : α × β) (_ : Unit) => X i q.2 q.1) (p := fun q => P q.1 q.2) hω (hw.prod hu) h1 hx hX' hP' ()

/-- **The trace against a contraction.** -/
theorem trcx {X : ι → β → α → T3} (hX : UD ω u w X) {P : α → β → T3} (hP : GG w u P) :
    ∑' p : ι × α × β, x p.1 * (P p.2.1 p.2.2 * X p.1 p.2.2 p.2.1) = tr (mm P (cx x X)) := by
  have s := trcx_sm hω hw hu hx hX hP
  rw [tr_eq_prod hw hu hP (cx_dd hω hu hw hx hX), s.tsum_prod,
    s.tsum_comm (f := fun p : ι × α × β => x p.1 * (P p.2.1 p.2.2 * X p.1 p.2.2 p.2.1))]
  refine tsum_congr fun q => ?_
  unfold cx
  rw [← mulL (cx_sm hω hx hX q.2 q.1)]
  exact tsum_congr fun i => by ring

theorem trcx' {X : ι → β → α → T3} (hX : UD ω u w X) {P : α → β → T3} (hP : GG w u P) :
    ∑' i, x i * tr (mm P (X i)) = tr (mm P (cx x X)) := by
  rw [← trcx hω hw hu hx hX hP, (trcx_sm hω hw hu hx hX hP).tsum_prod]
  refine tsum_congr fun i => ?_
  have hi : DD u w (X i) := hX.dd hω i
  rw [tr_eq_prod hw hu hP hi, ← mulL (sm_tr hw hu hP hi)]

end

/-- **Two blocks joined by a line.** -/
theorem nestA {a : α → ι → T3} {b : β → κ → T3} {G : α → β → T3}
    (s : Sm fun p : α × ι × β × κ => a p.1 p.2.1 * (G p.1 p.2.2.1 * b p.2.2.1 p.2.2.2)) (ha : ∀ g, Sm (a g)) (hb : ∀ g, Sm (b g))
    (hG : ∀ g, Sm fun g' => G g g' * ∑' q, b g' q) :
    ∑' p : α × ι × β × κ, a p.1 p.2.1 * (G p.1 p.2.2.1 * b p.2.2.1 p.2.2.2) = ∑' g, (∑' q, a g q) * ∑' g', G g g' * ∑' q, b g' q := by
  rw [s.tsum_prod]
  refine tsum_congr fun g => ?_
  rw [(s.fst g).tsum_prod, ← mulR (ha g)]
  refine tsum_congr fun q => ?_
  rw [((s.fst g).fst q).tsum_prod, ← mulL (hG g)]
  refine tsum_congr fun g' => ?_
  rw [← mulL (hb g'), ← mulL ((hb g').mul_left _)]

/-- **A cycle with two vertices.** -/
theorem loop4 {ω : ι → ℝ} {ω' : κ → ℝ} {w₁ : α → ℝ} {w₂ : β → ℝ} {w₃ : γ → ℝ} {w₄ : δ → ℝ} (hω : IsWt ω) (hω' : IsWt ω') (h₁ : IsWt w₁)
    (h₂ : IsWt w₂) (h₃ : IsWt w₃) (h₄ : IsWt w₄) {P : α → β → T3} {A : ι → β → γ → T3} {Q : γ → δ → T3} {B : κ → δ → α → T3}
    {y : ι → T3} {x : κ → T3} (hP : LL w₁ w₂ P) (hA : UD ω w₂ w₃ A) (hQ : LL w₃ w₄ Q) (hB : UD ω' w₄ w₁ B) (hy : Vd ω y) (hx : Vd ω' x)
    (s : Sm fun p : (α × δ) × γ × β × ι × κ => (P p.1.1 p.2.2.1 * (Q p.2.1 p.1.2)) * ((y p.2.2.2.1 * A p.2.2.2.1 p.2.2.1 p.2.1) *
      (x p.2.2.2.2 * B p.2.2.2.2 p.1.2 p.1.1))) :
    ∑' p : (α × δ) × γ × β × ι × κ, (P p.1.1 p.2.2.1 * (Q p.2.1 p.1.2)) * ((y p.2.2.2.1 * A p.2.2.2.1 p.2.2.1 p.2.1) *
      (x p.2.2.2.2 * B p.2.2.2.2 p.1.2 p.1.1)) = tr (mm (mm (mm P (cx y A)) Q) (cx x B)) := by
  have lA := (cx_dd hω h₂ h₃ hy hA).ll h₂ h₃
  have lPA := hP.mm_ll h₁ h₂ h₃ lA
  have lU := lPA.mm_ll h₁ h₃ h₄ hQ
  rw [tr_eq_prod h₁ h₄ (lU.gg h₁ h₄) (cx_dd hω' h₄ h₁ hx hB), s.tsum_prod]
  refine tsum_congr fun p => ?_
  have e : mm (mm P (cx y A)) Q p.1 p.2 * cx x B p.2 p.1 = ∑' c, (mm P (cx y A) p.1 c * Q c p.2) * cx x B p.2 p.1 :=
    (mulR (sm_ll h₁ h₃ h₄ lPA hQ p.1 p.2) _).symm
  rw [e, (s.fst p).tsum_prod]
  refine tsum_congr fun c => ?_
  have e1 : mm P (cx y A) p.1 c * Q c p.2 * cx x B p.2 p.1 = ∑' b, (P p.1 b * cx y A b c) * (Q c p.2 * cx x B p.2 p.1) := by
    rw [mulR (sm_ll h₁ h₂ h₃ hP lA p.1 c), mul_assoc]; rfl
  rw [e1, ((s.fst p).fst c).tsum_prod]
  refine tsum_congr fun b => ?_
  obtain ⟨s1, t1⟩ := tsum_mul_T3 (cx_sm hω hy hA b c) (cx_sm hω' hx hB p.2 p.1)
  rw [mulL s1 (P p.1 b * Q c p.2), t1]
  show P p.1 b * Q c p.2 * (cx y A b c * cx x B p.2 p.1) = _
  ring

end YMFlow.M3.Proofs.Retained
