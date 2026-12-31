module

public import YMFlow.M456.Proofs.QuadTransfer.Phi
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.M456.Statements.Local

/-!
# l.quadtransfer: `Φ_R` is gauge invariant

A gauge transformation conjugates every `Z_p` of `Y_R` by `g(0)` (x.sixth, `TreeClaims`), so `C_e(gU) =
Ad_{g(0)} C_e(U)`; a matrix `𝔪` which commutes with constant conjugation (`ConjInv`) gives a quadratic form of
the `C_e` invariant under `Ad`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)

open YMFlow

variable {N : ℕ}

theorem inner_adSU_left (V : SU N) (ξ η : Lie N) : inner ℝ (adSU V ξ) η = inner ℝ ξ (adSU V⁻¹ η) := by
  have h := (YMFlow.Lib.Taylor.adLI V).inner_map_map ξ (adSU V⁻¹ η)
  have h2 : (YMFlow.Lib.Taylor.adLI V) (adSU V⁻¹ η) = η := YMFlow.Lib.SUChart.adSU_adSU_inv V η
  rw [h2] at h
  exact h

/-- The quadratic form of `𝔪` on two Lie algebra elements at the links `e, f` is invariant under `Ad_V`. -/
theorem conjInv_pair {m : LMat N} (hm : m.ConjInv) (V : SU N) (e f : Link ℤ) (ξ η : Lie N) :
    ∑ a, ∑ b, m (e, a) (f, b) * inner ℝ (adSU V ξ) (lieBasis N a) * inner ℝ (adSU V η) (lieBasis N b) =
      ∑ a, ∑ b, m (e, a) (f, b) * inner ℝ ξ (lieBasis N a) * inner ℝ η (lieBasis N b) := by
  have hx : ∀ (ζ : Lie N) (a : LieIdx N), inner ℝ (adSU V ζ) (lieBasis N a) =
      ∑ β, inner ℝ ζ (lieBasis N β) * inner ℝ (lieBasis N β) (adSU V⁻¹ (lieBasis N a)) := fun ζ a => by
    rw [inner_adSU_left, (lieBasis N).sum_inner_mul_inner]
  have hc : ∀ x y : LieIdx N, ∑ a, ∑ b, inner ℝ (lieBasis N x) (adSU V⁻¹ (lieBasis N a)) * m (e, a) (f, b) *
      inner ℝ (lieBasis N y) (adSU V⁻¹ (lieBasis N b)) = m (e, x) (f, y) := fun x y => hm V⁻¹ (e, x) (f, y)
  have swap4 : ∀ T : LieIdx N → LieIdx N → LieIdx N → LieIdx N → ℝ,
      ∑ a, ∑ b, ∑ x, ∑ y, T a b x y = ∑ x, ∑ y, ∑ a, ∑ b, T a b x y := fun T =>
    calc ∑ a, ∑ b, ∑ x, ∑ y, T a b x y = ∑ a, ∑ x, ∑ b, ∑ y, T a b x y :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ x, ∑ a, ∑ b, ∑ y, T a b x y := Finset.sum_comm
      _ = ∑ x, ∑ a, ∑ y, ∑ b, T a b x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ a, ∑ b, T a b x y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  calc _ = ∑ a, ∑ b, ∑ x, ∑ y, m (e, a) (f, b) *
        (inner ℝ ξ (lieBasis N x) * inner ℝ (lieBasis N x) (adSU V⁻¹ (lieBasis N a))) *
        (inner ℝ η (lieBasis N y) * inner ℝ (lieBasis N y) (adSU V⁻¹ (lieBasis N b))) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hx ξ a, hx η b, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x, ∑ y, ∑ a, ∑ b, m (e, a) (f, b) *
        (inner ℝ ξ (lieBasis N x) * inner ℝ (lieBasis N x) (adSU V⁻¹ (lieBasis N a))) *
        (inner ℝ η (lieBasis N y) * inner ℝ (lieBasis N y) (adSU V⁻¹ (lieBasis N b))) := swap4 _
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← hc x y, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

theorem adSU_list_sum {β : Type} (V : SU N) (l : List β) (F : β → Lie N) :
    adSU V (l.map F).sum = (l.map fun b => adSU V (F b)).sum := by
  induction l with
  | nil => simp [YMFlow.Lib.SUChart.adSU_zero]
  | cons b l ih => simp [YMFlow.Lib.SUChart.adSU_add, ih]
/-- **`C_e(gU) = Ad_{g(0)} C_e(U)`** for the internal links of `Y_R`. -/
theorem cvec_gaugeAct (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {e : Link ℤ} (he : InBox R e) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) :
    cvec L R e (gaugeAct g U) = adSU (g 0) (cvec L R e U) := by
  have hZ := (hT.1 L 0 R hR hL).2.1 1 g U
  rw [cvec, cvec, adSU_list_sum]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  have h := hZ s.1 (plaqWithin_of_mem he hs)
  simp only [rootedPlaq, Real.sqrt_one, one_smul] at h
  rw [h, YMFlow.Lib.SUChart.adSU_smul]

/-- **`Φ_R` is gauge invariant.** -/
theorem gaugeInv_Phi (hT : Sixth.TreeClaims N) {L : ℕ+} {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ))
    {m : LMat N} (hm : m.ConjInv) : GaugeInv (Phi (N := N) L R m) := by
  intro g U
  unfold Phi
  refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
  have hsw : ∀ G : LieIdx N → Link ℤ → ℝ, ∑ a, ∑ f ∈ boxLinks R, G a f = ∑ f ∈ boxLinks R, ∑ a, G a f :=
    fun G => Finset.sum_comm
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hsw, hsw]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [cfun, cvec_gaugeAct hT hR hL (mem_boxLinks.1 he), cvec_gaugeAct hT hR hL (mem_boxLinks.1 hf)]
  exact conjInv_pair hm (g 0) e f _ _

end YMFlow.M456.Proofs.QuadTransfer
