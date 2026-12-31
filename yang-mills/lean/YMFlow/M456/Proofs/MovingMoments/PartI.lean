module

public import YMFlow.M456.Proofs.MovingMoments.Level
public import YMFlow.Lib.Torus.PA1

/-!
# l.movingmoments: part (i) at one level (13:281-295)

The facts at one level (`LevelHyp`: the law and its energy, x.sixth, x.rootcomparisons and Step 1) and of the
filtered linear solution at one radius (`LinHyp`: x.linearsolution and the `ℓ¹` bound) give the replacement
data `Repl` for every plaquette of `Y_{⌊r/2⌋}`, hence the second and the fourth moments up to explicit errors.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- The facts at one level `m` (`α = β_m`, `μ = μ_m`, `H = H_m`, `Mq = cgm_m`, `Cv = C_m`, `Kk = K_m`): the
law, x.sixth (`B`, the plaquettes and the links), x.rootcomparisons (`Cr`), Step 1 (`V₁`). -/
structure LevelHyp (μ : Measure (Field (Torus L) (SU N))) (H : Field (Torus L) (SU N) → ℝ)
    (Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ) (α : ℝ) (Cv Kk : Kern) (B Cr V₁ : ℝ) :
    Prop where
  hN : 0 < N
  hprob : IsProbabilityMeasure μ
  hH : HS.IsSmooth H
  hG : GaugeInv H
  hμ : μ = (HS.haar (Link (Torus L)) N).withDensity (fun U => ENNReal.ofReal (Real.exp (-H U)))
  hM : ∀ V B, Mq V B = HS.vHess H V B
  hT : Sixth.TreeClaims N
  hα : 1 ≤ α
  hB : 0 ≤ B
  hCr : 0 ≤ Cr
  hZ : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 4 * r < (L : ℕ) → ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q →
    LpLe μ 6 (fun U => ‖rootedPlaq α z r U (plaqAt z q)‖) B
  hDd : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 20 * r < (L : ℕ) →
    ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox r e' → PlaqWithin (InCube 0 r) q →
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi z r (plaqAt z q) (lieBasis N a)) (rootedField z r U) (linkAt z e') -
        curlTest q e' • lieBasis N a‖) (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))
  hDb : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 20 * r < (L : ℕ) → ∀ e e' : Link ℤ, InBox r e → InBox r e' →
    LpLe μ 2 (fun U => matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
      Kk e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))) (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))
  hZe : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 4 * r < (L : ℕ) → ∀ e : Link ℤ, InBox r e →
    LpLe μ 6 (fun U => ‖rootedLink α z r U (linkAt z e)‖) (B * r)
  hrc : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 20 * r < (L : ℕ) → ∀ e : Link ℤ, InBox r e →
    LpLe μ 3 (fun U => ‖rootedLink α z r U (linkAt z e) -
      ((rootDecomp z e.1 e.2).map fun s => (s.2 : ℝ) • rootedPlaq α z r U s.1).sum‖)
      (Cr * (r : ℝ) ^ 2 * α ^ (-(1 / 2 : ℝ)))
  hvar : ∀ (z : Pt (Torus L)) (r : ℕ), 1 ≤ r → 4 * r < (L : ℕ) → ∀ q : Plaq ℤ, PlaqWithin (InCube 0 r) q →
    ∀ a : LieIdx N, ∫ U, Zq α z r q a U ^ 2 ∂μ ≤
      lieInner (testField q (lieBasis N a)) (Cv.act (testField q (lieBasis N a))) + V₁ * α⁻¹

/-- The filtered linear solution at the radius `r` (x.linearsolution, with its `ℓ¹` bound `Λ`). -/
structure LinHyp (Cv Kk : Kern) (r : ℕ) (ft : Plaq ℤ → LieIdx N → Field ℤ (Lie N)) (Cl Λ : ℝ) : Prop where
  hsupp : ∀ q a e, ¬ InBox r e → ft q a e = 0
  hΛ : ∀ q a, ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖ft q a e‖ ≤ Λ
  hres : ∀ q : Plaq ℤ, PlaqWithin (InCube 0 (r / 2)) q → ∀ a : LieIdx N,
    lieInner (testField q (lieBasis N a)) (Cv.act (testField q (lieBasis N a))) -
        2 * lieInner (testField q (lieBasis N a)) (ft q a) + lieInner (ft q a) (Kk.act (ft q a)) ≤
      Cl * (r : ℝ) ^ (-4 : ℤ)
  htr : ∀ q : Plaq ℤ, PlaqWithin (InCube 0 (r / 2)) q → ∀ (a : LieIdx N) (q' : Plaq ℤ) (a' : LieIdx N),
    |lieInner (testField q' (lieBasis N a')) (ft q a - Cv.act (testField q (lieBasis N a)))| ≤
      Cl * (r : ℝ) ^ (-4 : ℤ)

theorem plaqWithin_mono {a b : ℕ} (hab : a ≤ b) {q : Plaq ℤ} (h : PlaqWithin (InCube 0 a) q) :
    PlaqWithin (InCube 0 b) q := fun k => by
  have hb : (a : ℤ) ≤ b := by exact_mod_cast hab
  refine ⟨fun i => ((h k).1 i).trans hb, fun i => ((h k).2 i).trans hb⟩

theorem plaqWithin_half {r : ℕ} {q : Plaq ℤ} (h : PlaqWithin (InCube 0 (r / 2)) q) :
    PlaqWithin (InCube 0 r) q :=
  plaqWithin_mono (Nat.div_le_self r 2) h

/-- `⟨f_{q,ξ}, g - g'⟩ = ⟨f_{q,ξ}, g⟩ - ⟨f_{q,ξ}, g'⟩` (the sums are finite). -/
theorem lieInner_testField_sub (q : Plaq ℤ) (ξ : Lie N) (g g' : Field ℤ (Lie N)) :
    lieInner (testField q ξ) (g - g') = lieInner (testField q ξ) g - lieInner (testField q ξ) g' := by
  have hz : ∀ e ∉ Finset.univ.image q.links, testField q ξ e = 0 := fun e he => by
    simp only [testField, YMFlow.Lib.Torus.curlTest_support q e he, zero_smul]
  unfold lieInner
  rw [tsum_eq_sum (s := Finset.univ.image q.links) fun e he => by rw [hz e he, inner_zero_left],
    tsum_eq_sum (s := Finset.univ.image q.links) fun e he => by rw [hz e he, inner_zero_left],
    tsum_eq_sum (s := Finset.univ.image q.links) fun e he => by rw [hz e he, inner_zero_left],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.sub_apply, inner_sub_right]

/-- The bound of the residual at one radius: `Cl r^{-4} + V₁/α + 2ΛD + Λ²D + (D_N(1+r)² + N²/2)α⁻¹Λ²`. -/
def resB (N : ℕ) (r : ℕ) (α Cl V₁ Λ D : ℝ) : ℝ :=
  Cl * (r : ℝ) ^ (-4 : ℤ) + V₁ * α⁻¹ + 2 * (Λ * D) + Λ ^ 2 * D +
    (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2

section Level

variable {μ : Measure (Field (Torus L) (SU N))} {H : Field (Torus L) (SU N) → ℝ}
  {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} {α : ℝ} {Cv Kk : Kern} {B Cr V₁ : ℝ}
  {r : ℕ} {ft : Plaq ℤ → LieIdx N → Field ℤ (Lie N)} {Cl Λ : ℝ}

theorem LinHyp.Λ_nonneg (hl : LinHyp Cv Kk r ft Cl Λ) (q : Plaq ℤ) (a : LieIdx N) : 0 ≤ Λ :=
  (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hl.hΛ q a)

/-- **The replacement at one level** (13:281-289): the data `Repl` for `f = f̃_{q₀,a₀}` with the residual
`‖g - Z‖₂ ≤ (resB)^{1/2}`. -/
theorem LevelHyp.repl (h : LevelHyp μ H Mq α Cv Kk B Cr V₁) (hl : LinHyp Cv Kk r ft Cl Λ) (z : Pt (Torus L))
    (hr : 1 ≤ r) (hL : 20 * r < (L : ℕ)) {q₀ : Plaq ℤ} (hq₀ : PlaqWithin (InCube 0 (r / 2)) q₀)
    (a₀ : LieIdx N) :
    ∃ g, Repl μ α z r q₀ a₀ (ft q₀ a₀) g B Λ (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))
      (Real.sqrt (resB N r α Cl V₁ Λ (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ))))) := by
  haveI := h.hprob
  have hα0 : 0 < α := zero_lt_one.trans_le h.hα
  have hD0 : 0 ≤ Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg h.hCr (by positivity)) (Real.rpow_nonneg hα0.le _)
  have hL4 : 4 * r < (L : ℕ) := by omega
  have hq₀' := plaqWithin_half hq₀
  have hRp := repl_of_resid h.hN h.hH h.hG h.hμ h.hM hα0 hr hL4 h.hT hq₀' a₀ Kk (ft q₀ a₀) (hl.hsupp q₀ a₀)
    h.hB (hl.hΛ q₀ a₀) hD0 hD0 (fun e he e' he' => h.hDb z r hr hL e e' (YMFlow.Lib.Misc.mem_boxLinks.mp he) (YMFlow.Lib.Misc.mem_boxLinks.mp he'))
    (fun q hq a => lpLe_Zq (h.hZ z r hr hL4 q hq) a)
    (fun q hq a e he => h.hDd z r hr hL e q a (YMFlow.Lib.Misc.mem_boxLinks.mp he) hq)
  refine ⟨_, { hRp with hδ := Real.sqrt_nonneg _, hres := lpLe_mono hRp.hres (Real.sqrt_le_sqrt ?_) }⟩
  have hn := resid_num_le (hl.hsupp q₀ a₀) Cv Kk (h.hvar z r hr hL4 q₀ hq₀' a₀) (hl.hres q₀ hq₀ a₀)
    (Λ := Λ) (D := Cr * (1 + r) * α ^ (-(1 / 2 : ℝ))) (δ := Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))
    (Cs := (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2)
  unfold resB
  linarith

/-- **The second moment at one level** (13:291-295, `l = 2`). -/
theorem LevelHyp.two (h : LevelHyp μ H Mq α Cv Kk B Cr V₁) (hl : LinHyp Cv Kk r ft Cl Λ) (z : Pt (Torus L))
    (hr : 1 ≤ r) (hL : 20 * r < (L : ℕ)) {q₀ q₁ : Plaq ℤ} (hq₀ : PlaqWithin (InCube 0 (r / 2)) q₀)
    (hq₁ : PlaqWithin (InCube 0 (r / 2)) q₁) (a₀ a₁ : LieIdx N) :
    |∫ U, Zq α z r q₀ a₀ U * Zq α z r q₁ a₁ U ∂μ -
        lieInner (testField q₁ (lieBasis N a₁)) (Cv.act (testField q₀ (lieBasis N a₀)))| ≤
      Real.sqrt (resB N r α Cl V₁ Λ (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))) * B +
        (Λ * (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ))) + Cl * (r : ℝ) ^ (-4 : ℤ)) := by
  haveI := h.hprob
  obtain ⟨g, hR⟩ := h.repl hl z hr hL hq₀ a₀
  have hε : 0 ≤ Cl * (r : ℝ) ^ (-4 : ℤ) := (abs_nonneg _).trans (hl.htr q₀ hq₀ a₀ q₁ a₁)
  refine hR.moment_two (plaqWithin_half hq₀) (plaqWithin_half hq₁) a₁ ?_ hε (hl.Λ_nonneg q₀ a₀)
  have := hl.htr q₀ hq₀ a₀ q₁ a₁
  rwa [lieInner_testField_sub] at this

/-- **The fourth moment at one level** (13:291-295, `l = 4`): `E[Z⁰Z¹Z²Z³]` up to the pairs. -/
theorem LevelHyp.four (h : LevelHyp μ H Mq α Cv Kk B Cr V₁) (hl : LinHyp Cv Kk r ft Cl Λ) (z : Pt (Torus L))
    (hr : 1 ≤ r) (hL : 20 * r < (L : ℕ)) {q : Fin 4 → Plaq ℤ} (hq : ∀ i, PlaqWithin (InCube 0 (r / 2)) (q i))
    (a : Fin 4 → LieIdx N) :
    |∫ U, Zq α z r (q 0) (a 0) U * (Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U *
        Zq α z r (q 3) (a 3) U) ∂μ -
      (lieInner (testField (q 1) (lieBasis N (a 1))) (Cv.act (testField (q 0) (lieBasis N (a 0)))) *
          ∫ U, Zq α z r (q 2) (a 2) U * Zq α z r (q 3) (a 3) U ∂μ +
        lieInner (testField (q 2) (lieBasis N (a 2))) (Cv.act (testField (q 0) (lieBasis N (a 0)))) *
          ∫ U, Zq α z r (q 1) (a 1) U * Zq α z r (q 3) (a 3) U ∂μ +
        lieInner (testField (q 3) (lieBasis N (a 3))) (Cv.act (testField (q 0) (lieBasis N (a 0)))) *
          ∫ U, Zq α z r (q 1) (a 1) U * Zq α z r (q 2) (a 2) U ∂μ)| ≤
      Real.sqrt (resB N r α Cl V₁ Λ (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ)))) * B ^ 3 +
        3 * ((Λ * (Cr * (1 + r) * α ^ (-(1 / 2 : ℝ))) + Cl * (r : ℝ) ^ (-4 : ℤ)) * B ^ 2) := by
  haveI := h.hprob
  obtain ⟨g, hR⟩ := h.repl hl z hr hL (hq 0) (a 0)
  have hε : 0 ≤ Cl * (r : ℝ) ^ (-4 : ℤ) := (abs_nonneg _).trans (hl.htr (q 0) (hq 0) (a 0) (q 0) (a 0))
  refine hR.moment_four (c := fun i =>
      lieInner (testField (q i) (lieBasis N (a i))) (Cv.act (testField (q 0) (lieBasis N (a 0)))))
    (fun i => plaqWithin_half (hq i)) (fun i => ?_) hε (hl.Λ_nonneg (q 0) (a 0))
  have := hl.htr (q 0) (hq 0) (a 0) (q i) (a i)
  rwa [lieInner_testField_sub] at this

end Level

end YMFlow.M456.Proofs.MovingMoments
