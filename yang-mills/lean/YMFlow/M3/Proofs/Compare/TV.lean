module

public import YMFlow.M3.Proofs.Compare.Fd
public import YMFlow.M3.Proofs.Compare.SizeOps

/-!
# l.compare: the graphs with two vertices as the sums of l.twovertices

`Two` (the sum over the configurations of two vertices with three slots each, the slot `0` of the first vertex in the
cell) is l.twovertices' `twoVertexSum` (`two_eq_tvs`), and part (i) of l.twovertices bounds it (`tv_i`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-- The weight of a graph as a function of the two configurations. -/
@[expose] def wTV (w : (I6 → JSite) → ℝ) (c₁ c₂ : Fin (0 + 3) → JSlot N) : ℝ := w fun r => (Sum.elim c₁ c₂ r).1

/-- The vertex as a power series. -/
@[expose] def vTV (V : (Fin 3 → JSlot N) → T3) (c : Fin (0 + 3) → JSlot N) : Fin 3 → ℝ := fun j => V c j

theorem summand_eq (V V' : (Fin 3 → JSlot N) → T3) (w : (I6 → JSite) → ℝ) (L₀ L₁ L₂ : TKer N JSite JSite) (n : Fin 3)
    (c₁ c₂ : Fin 3 → JSlot N) :
    twoVertexSummand b (vTV V) (vTV V') ![L₀, L₁, L₂] (wTV w) n (c₁, c₂) =
      (if sCellPt b (Sum.elim c₁ c₂ (.inl 0)).1 = 0 then
        w (fun r => (Sum.elim c₁ c₂ r).1) • (V22 V V' (Sum.elim c₁ c₂) * L3 L₀ L₁ L₂ (Sum.elim c₁ c₂)) else 0) n := by
  unfold twoVertexSummand
  by_cases h : sCellPt b (c₁ 0).1 = 0
  · rw [if_pos h, if_pos (show sCellPt b (Sum.elim c₁ c₂ (.inl 0)).1 = 0 from h), T3.coefProd_eq_prod, Fin.prod_univ_five]
    show w _ * _ = w _ * _
    congr 1
    show (V c₁ * V' c₂ * lin L₀ ![c₁ 0, c₂ 0] * lin L₁ ![c₁ 1, c₂ 1] * lin L₂ ![c₁ 2, c₂ 2]) n =
      (V c₁ * V' c₂ * (lin L₀ ![c₁ 0, c₂ 0] * lin L₁ ![c₁ 1, c₂ 1] * lin L₂ ![c₁ 2, c₂ 2])) n
    rw [mul_assoc (V c₁ * V' c₂), mul_assoc (V c₁ * V' c₂)]
  · rw [if_neg h, if_neg (show ¬sCellPt b (Sum.elim c₁ c₂ (.inl 0)).1 = 0 from h)]
    rfl

/-- **`Two` is the sum of l.twovertices.** -/
theorem two_eq_tvs {V V' : (Fin 3 → JSlot N) → T3} {w : (I6 → JSite) → ℝ} {L₀ L₁ L₂ : TKer N JSite JSite}
    (hs : SmC b (.inl 0) w fun s => V22 V V' s * L3 L₀ L₁ L₂ s) (n : Fin 3) :
    Two b V V' (.inl 0) w L₀ L₁ L₂ n = twoVertexSum b (vTV V) (vTV V') ![L₀, L₁, L₂] (wTV w) n := by
  unfold Two CG twoVertexSum
  have hsum := hs.summable
  dsimp only at hsum ⊢
  rw [T3.tsum_apply hsum, ← (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (JSlot N)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [summand_eq]
  rfl

theorem sm_of_tvs {V V' : (Fin 3 → JSlot N) → T3} {w : (I6 → JSite) → ℝ} {L₀ L₁ L₂ : TKer N JSite JSite}
    (h : ∀ n, Summable fun p => |twoVertexSummand b (vTV V) (vTV V') ![L₀, L₁, L₂] (wTV w) n p|) :
    SmC b (.inl 0) w fun s => V22 V V' s * L3 L₀ L₁ L₂ s := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (JSlot N))
  have h' : ∀ n, Summable fun s : I6 → JSlot N =>
      |(if sCellPt b (s (.inl 0)).1 = 0 then w (fun r => (s r).1) • (V22 V V' s * L3 L₀ L₁ L₂ s) else 0) n| := fun n => by
    refine ((e.summable_iff (f := fun p => |twoVertexSummand b (vTV V) (vTV V') ![L₀, L₁, L₂] (wTV w) n p|)).2
      (h n)).congr fun s => ?_
    show |twoVertexSummand b (vTV V) (vTV V') ![L₀, L₁, L₂] (wTV w) n (e s)| = _
    have : e s = (fun i => s (.inl i), fun i => s (.inr i)) := rfl
    rw [this, summand_eq]
    have hs : Sum.elim (fun i => s (.inl i)) (fun i => s (.inr i)) = s := funext fun r => by rcases r with r | r <;> rfl
    rw [hs]
  exact ((h' 0).add (h' 1)).add (h' 2)

/-- **Part (i) of l.twovertices for the sums `Two`.** -/
theorem tv_i (hTV : TwoVertices.Stmt N) (hb : 1 ≤ b) {X : Lie N} (hX : ‖X‖ = 1) {V V' : ℝ → (Fin 3 → JSlot N) → T3}
    (hV : IsVertex b X fun R => vTV (V R)) (hV' : IsVertex b X fun R => vTV (V' R)) {L : Fin 3 → ℝ → TKer N JSite JSite}
    {Sz : Fin 3 → ℝ → ℝ} (hL : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a))
    {Ψ : ℝ → ℝ} (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R) {w : ℝ → (I6 → JSite) → ℝ} {C₀ : ℝ}
    (hw : ∀ R (c₁ c₂ : Fin (0 + 3) → JSlot N), 2 ≤ R → |wTV (w R) c₁ c₂| ≤ Ψ R * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ C₀)
    (hsupp : ∀ R n (c₁ c₂ : Fin (0 + 3) → JSlot N), 2 ≤ R →
      twoVertexSummand b (vTV (V R)) (vTV (V' R)) (fun a => L a R) (wTV (w R)) n (c₁, c₂) ≠ 0 →
      R - C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤ enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤ 2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂))) :
    (∀ R, 2 ≤ R → SmC b (.inl 0) (w R) fun s => V22 (V R) (V' R) s * L3 (L 0 R) (L 1 R) (L 2 R) s) ∧
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |Two b (V R) (V' R) (.inl 0) (w R) (L 0 R) (L 1 R) (L 2 R) 2| ≤
      C * Ψ R * Sz 0 R * Sz 1 R * Sz 2 R * R ^ 8 * (1 + Real.log R) ^ C := by
  obtain ⟨h1, -, -, ⟨C, hC⟩, -⟩ := hTV b hb X hX 0 0 (fun R => vTV (V R)) (fun R => vTV (V' R)) hV hV' L Sz Ψ
    (fun R => wTV (w R)) C₀ hΨ hL hw hsupp
  have eL : ∀ R, (fun a => L a R) = ![L 0 R, L 1 R, L 2 R] := fun R => funext fun a => by fin_cases a <;> rfl
  have hsm : ∀ R, 2 ≤ R → SmC b (.inl 0) (w R) fun s => V22 (V R) (V' R) s * L3 (L 0 R) (L 1 R) (L 2 R) s :=
    fun R hR => sm_of_tvs fun n => by have := h1 R hR n; rwa [eL R] at this
  refine ⟨hsm, C, fun R hR => ?_⟩
  rw [two_eq_tvs (hsm R hR), ← eL R]
  have := hC R hR
  rwa [mul_one] at this

end YMFlow.M3.Proofs.Compare
