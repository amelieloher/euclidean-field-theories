module

public import YMFlow.M3.Proofs.FieldEnergyS.LimA1
public import YMFlow.M3.Proofs.FieldEnergyS.LimT
public import YMFlow.M3.Proofs.FieldEnergyS.SymD

/-!
# l.fieldenergy, Part B: `a_{∞,2} = 2[t²]𝔉₂` from a critical family on a sequence of tori (B:63-79)

`CSeq.dfam`: the densities at the cell of the origin form a `DFam`. `CSeq.energy`: if the second derivatives of
`F₂(exp(B))`, which is the sum of the graphs up to a constant, converge to `K_{W₂} + aK_{W₀}`, then `2 frakF2 … 2 = a`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε c₀ : ℝ} {Cj : ℕ → ℝ} {T : Type} {TT : ℕ+ → Type} {K : Construction N ε} {W0 : LocalAction N c₀ Cj}
  {r r' : ℝ} {Lc : ℕ → ℕ+} {UZ : Field ℤ (SU N) → Field ℤ (SU N)}
  {CZ LZ : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
  {UT : ∀ m, Field (Torus (Lc m)) (SU N) → Field (Torus (YMFlow.Lib.Critical.fS K Lc m)) (SU N)} {c₁ C₁ C₂ : ℕ → ℝ}
  {G : GaugeCond N T TT} {δ c : ℝ} {C : ℕ → ℝ} {k a θ μ κ : ℝ}

/-- A subsequence of the tori. -/
theorem CSeq.sub (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    YMFlow.Lib.Critical.CSeq K W0 r r' (fun n => Lc (ψ n)) UZ CZ LZ (fun n => UT (ψ n)) c₁ C₁ C₂ where
  hL := h.hL.comp hψ
  r0 := h.r0
  r'0 := h.r'0
  log := h.log
  famZ := h.famZ
  famT n := h.famT (ψ n)
  uniq n := h.uniq (ψ n)
  c10 := h.c10
  bT n m := h.bT n (ψ m)
  C20 := h.C20
  cmp := h.cmp

theorem GSeq.sub (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
    GSeq K.b G (YMFlow.Lib.Critical.fS K fun n => Lc (ψ n)) δ c C where
  hN := g.hN
  hL := g.hL.comp hψ
  δ0 := g.δ0
  c0 := g.c0
  ok := ⟨g.ok.1, g.ok.2.1, fun m => g.ok.2.2.1 (ψ m), fun m => g.ok.2.2.2 (ψ m)⟩
  onZ := g.onZ
  onT m := g.onT (ψ m)
  conv := g.conv

variable (h : YMFlow.Lib.Critical.CSeq K W0 r r' Lc UZ CZ LZ UT c₁ C₁ C₂) (g : GSeq K.b G (YMFlow.Lib.Critical.fS K Lc) δ c C) (W1 W2 : LocalAction N c₀ Cj)
  (H : HaarChart N)
include h g

theorem CSeq.dfam (R : GR K c₀ c c₁ k a θ μ κ) (hk : ∀ n q : ℕ, n < 3 → q < 7 → ∀ Γ : VacGraph n q, GOK Γ → ∀ s₀ : Fin q,
    ∀ D : Fin q → Fin q → ℝ, PMet D → ∑ s, D s s₀ ≤ k * slen Γ D) :
    DFam h.hL θ (fun m => eB K W0 W1 W2 H G UT m (cellAt K Lc m 0))
      fun u => eLim K W0 W1 W2 H G (YMFlow.Lib.Critical.lnJ u) (YMFlow.Lib.Critical.ulim UZ u) (lZJ K G UZ CZ u) where
  θ0 := R.hr.θ0
  sm m := (CSeq.eB_smooth (h := h)) g W1 W2 H m _
  lim ψ hψ _ _ hA := (CSeq.eB_tendsto (h := CSeq.sub h ψ hψ)) (g.sub ψ hψ) W1 W2 H R hA hk

/-- **`2[t²]𝔉₂ = a`.** -/
theorem CSeq.energy (hFM : M2.FieldMaxwell.Stmt N) (h0 : 0 < c₀) (hM0 : W0.HasMaxwell 1) (hM2 : W2.HasMaxwell 0)
    (hu : YMFlow.Lib.Critical.Uniq K W0 r r' UT)
    (htg : ∀ m, ∀ v : Pt (Torus (YMFlow.Lib.Critical.fS K Lc m)), InCoarseT K.b v → ∀ τ, (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp ((G.tgT (YMFlow.Lib.Critical.fS K Lc m)).shift v τ) ↔
      (G.tgT (YMFlow.Lib.Critical.fS K Lc m)).comp τ) (hrep : G.tgZ.IsRepOn (InCoarseZ K.b) (InCellB K.b)) {cH : ℝ} (hcH : 0 < cH)
    (hpos : ∀ m V, (∀ f, absSU (V f) ≤ r') → M2.HessGeT (critHessT K W0 V (UT m V)) cH)
    (hb : ∀ n, M2.CritCoeff.BoundZ K W0 r r' n (c₁ n) (C₁ n)) (h3 : M2.CriticalField.PartIII K W0 r r') {X : Lie N}
    (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) (a : ℝ)
    {F : ∀ m, Field (Torus (Lc m)) (Lie N) → ℝ} {κ : ℕ → ℝ}
    (hF : ∀ m, ∀ᶠ B in 𝓝 (0 : Field (Torus (Lc m)) (Lie N)), F m B = graphSumT K W0 W1 W2 H (expField B) (UT m (expField B))
      (G.tgT (YMFlow.Lib.Critical.fS K Lc m)) (G.onT (YMFlow.Lib.Critical.fS K Lc m)) 2 le_rfl + κ m)
    (hl : ∀ (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N), Tendsto (fun m => dirDeriv (F m) 0 (fun r => projLink (Lc m) (es r)) Ys)
      atTop (𝓝 (coverForm W2.a 2 one_le_two es Ys + a * coverForm W0.a 2 one_le_two es Ys))) :
    2 * frakF2 K W0 W1 W2 H X G.tgZ G.onZ G0 2 = a := by
  obtain ⟨k, hk1, hk⟩ := graphs_const
  obtain ⟨a', θ, μ, κ', R⟩ := GR.exists K h0 g.c0 h.c10 hk1
  have hD := (CSeq.dfam (h := h)) g W1 W2 H R hk
  rw [← (CSeq.eLim_A1 (h := h)) g W1 W2 hrep H R.hr R.pos.2.2 hcH hpos hb h3 hX hG0]
  refine hD.final hFM hX W0 W2 hM0 hM2 a (fun m φ A => (CSeq.eB_grad (h := h)) g W1 W2 H hu m _ φ A) (fun m => ?_) hl (κ := κ)
  filter_upwards [hF m, (CSeq.good_ev (h := h)) g W1 W2 H m] with B h1 hB
  rw [h1, graphSumT_split (hχ := cellAt_part K Lc m)]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (CSeq.eB_shift (h := h) (g := g) hu htg hB y).symm

end YMFlow.M3.Proofs.FieldEnergyS
