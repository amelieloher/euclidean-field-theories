module

public import YMFlow.M3.Proofs.Compare.CubK
public import YMFlow.M3.Proofs.Compare.Dvid

/-!
# l.compare: the graphs of the derivative are `O(R⁻¹(1 + log R)^C)` (Steps 2 and 4, B:724-755)

The graphs with a difference of weights and the ghost graphs with a commutator line, by l.twovertices (i).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.M3.TwoVertices YMFlow.Lib.Ward

variable {N : ℕ} {b : ℕ}

/-! ## The difference of the weights of the lines `0` and `1` -/

section Weight

variable {χ : ℝ → ℝ} (hχ : IsCutoff χ)

include hχ in
theorem we_bd : ∃ L : ℝ, 0 ≤ L ∧ ∀ R (c₁ c₂ : Fin (0 + 3) → JSlot N), 2 ≤ R →
    |wTV (wE b (chiR χ R)) c₁ c₂| ≤ L * R⁻¹ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ (6 : ℝ) := by
  obtain ⟨L, hL, h⟩ := YMFlow.Lib.Misc.chiR_sub_le hχ
  refine ⟨4 * L, by positivity, fun R c₁ c₂ hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRi : 0 < R⁻¹ := inv_pos.2 hR0
  have a0 := near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c₁ 0) (YMFlow.Lib.LatticeSym.cfgDist_ge c₂ 0)
  have a1 := near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c₁ 1) (YMFlow.Lib.LatticeSym.cfgDist_ge c₂ 1)
  have hM : 0 ≤ max (cfgDist b c₁) (cfgDist b c₂) := (cfgDist_nonneg c₁).trans (le_max_left _ _)
  set M := max (cfgDist b c₁) (cfgDist b c₂)
  set y := (jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1
  set y' := (jointSiteSites b).pos (c₁ 1).1 - (jointSiteSites b).pos (c₂ 1).1
  have t := enorm4_tri y (cdx b c₁ c₂) y'
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm (cdx b c₁ c₂)] at t
  refine (h R hR0 y y').trans ?_
  rw [div_eq_mul_inv]
  have h2 : L * enorm4 (y - y') ≤ L * (4 * M) := mul_le_mul_of_nonneg_left (by linarith) hL
  calc L * enorm4 (y - y') * R⁻¹ ≤ L * (4 * M) * R⁻¹ := mul_le_mul_of_nonneg_right h2 hRi.le
    _ ≤ 4 * L * R⁻¹ * (1 + M) ^ (6 : ℝ) := by nlinarith [mul_nonneg hL hRi.le, one_le_rpow_six hM]

include hχ in
theorem we_supp {R : ℝ} (hR : 2 ≤ R) (c₁ c₂ : Fin (0 + 3) → JSlot N) (h : wTV (wE b (chiR χ R)) c₁ c₂ ≠ 0) :
    R - 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤ enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
      enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤ 2 * R + 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂)) := by
  have a0 := near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c₁ 0) (YMFlow.Lib.LatticeSym.cfgDist_ge c₂ 0)
  have a1 := near_cdx (YMFlow.Lib.LatticeSym.cfgDist_ge (b := b) c₁ 1) (YMFlow.Lib.LatticeSym.cfgDist_ge c₂ 1)
  have hM : 0 ≤ max (cfgDist b c₁) (cfgDist b c₂) := (cfgDist_nonneg c₁).trans (le_max_left _ _)
  set y := (jointSiteSites b).pos (c₁ 0).1 - (jointSiteSites b).pos (c₂ 0).1
  set y' := (jointSiteSites b).pos (c₁ 1).1 - (jointSiteSites b).pos (c₂ 1).1
  have h' : chiR χ R y - chiR χ R y' ≠ 0 := h
  obtain ⟨b1, b2⟩ := YMFlow.Lib.Misc.chiR_ne_annulus hχ (by linarith) h'
  have t1 := enorm4_tri y (cdx b c₁ c₂) y'
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm (cdx b c₁ c₂)] at t1
  have t2 := YMFlow.Lib.Misc.enorm4_le_add y (cdx b c₁ c₂)
  have t3 := YMFlow.Lib.Misc.enorm4_le_add (cdx b c₁ c₂) y
  rw [← YMFlow.Lib.Misc.enorm4_sub_comm (cdx b c₁ c₂)] at t3
  show _ ≤ enorm4 (cdx b c₁ c₂) ∧ enorm4 (cdx b c₁ c₂) ≤ _
  constructor <;> linarith

end Weight

/-! ## The bounds -/

theorem sz_le_one {p q r : ℝ} (h : p + q + r + 8 ≤ 0) {R : ℝ} (hR : 2 ≤ R) : R ^ p * R ^ q * R ^ r * R ^ 8 ≤ 1 := by
  have hR0 : 0 < R := by linarith
  rw [← Real.rpow_natCast R 8, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by push_cast; linarith)

theorem or_sz {f : ℝ → ℝ} {L C p q r : ℝ} (hL : 0 ≤ L) (hp : p + q + r + 8 ≤ 0)
    (h : ∀ R, 2 ≤ R → |f R| ≤ C * (L * R⁻¹) * R ^ p * R ^ q * R ^ r * R ^ 8 * (1 + Real.log R) ^ C) : OR f :=
  OR.of_bound (C := C) (P := fun R => L * R⁻¹ * (R ^ p * R ^ q * R ^ r * R ^ 8)) (D := L) (fun R hR => (h R hR).trans (le_of_eq (by ring)))
    fun R hR => by
      have hR0 : 0 < R := by linarith
      have h1 := sz_le_one hp hR
      have h2 : 0 ≤ L * R⁻¹ := mul_nonneg hL (inv_nonneg.2 hR0.le)
      exact ⟨by positivity, mul_le_of_le_one_right h2 h1⟩

section Graph

variable (hTV : TwoVertices.Stmt N) (hb : 1 ≤ b) {X : Lie N} (hX : ‖X‖ = 1) {V V' : (Fin 3 → JSlot N) → T3}
  (hV : VOk X (jointSiteSites b) fun _ : Unit => V) (hV' : VOk X (jointSiteSites b) fun _ : Unit => V') {p q r : ℝ} (hp : p + q + r + 8 ≤ 0)
  {L : ℝ} (hL : 0 ≤ L)

include hTV hb hX hV hV' hp hL

/-- A graph with a difference of weights. -/
theorem or_wt {L₀ L₁ L₂ : ℝ → TKer N JSite JSite}
    (h₀ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₀ fun R => R ^ p)
    (h₁ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₁ fun R => R ^ q)
    (h₂ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₂ fun R => R ^ r) {w : ℝ → (I6 → JSite) → ℝ}
    (hw : ∀ R (c₁ c₂ : Fin (0 + 3) → JSlot N), 2 ≤ R → |wTV (w R) c₁ c₂| ≤ L * R⁻¹ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ (6 : ℝ))
    (hs : ∀ R, 2 ≤ R → ∀ c₁ c₂ : Fin (0 + 3) → JSlot N, wTV (w R) c₁ c₂ ≠ 0 →
      R - 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤ enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤ 2 * R + 6 * (1 + max (cfgDist b c₁) (cfgDist b c₂))) :
    OR fun R => CG b (.inl 0) (w R) (fun s => V22 V V' s * L3 (L₀ R) (L₁ R) (L₂ R) s) 2 := by
  have hb0 : 0 < b := hb
  obtain ⟨-, C, hC⟩ := tv_i hTV hb hX (V := fun _ => V) (V' := fun _ => V') (VOk.isVertex_const hb0 hV) (VOk.isVertex_const hb0 hV')
    (L := ![L₀, L₁, L₂]) (Sz := ![fun R => R ^ p, fun R => R ^ q, fun R => R ^ r]) (fun a => by fin_cases a; exacts [h₀, h₁, h₂])
    (Ψ := fun R => L * R⁻¹) (fun R hR => mul_nonneg hL (inv_nonneg.2 (by linarith))) (w := w) (C₀ := 6) hw
    fun R n c₁ c₂ hR h => hs R hR c₁ c₂ fun h0 => h (by
      unfold twoVertexSummand
      split_ifs
      · exact mul_eq_zero_of_left h0 _
      · rfl)
  exact or_sz hL hp hC

/-- A graph with a commutator line. -/
theorem or_kap {J₁ J₂ : (Fin 2 → JSlot N) → T3} (j₁ : VOk X (jointSiteSites b) fun _ : Unit => J₁)
    (j₂ : VOk X (jointSiteSites b) fun _ : Unit => J₂) {L₁ m L₂ : ℝ → TKer N JSite JSite}
    (h₁ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₁ fun R => R ^ p)
    (hm : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) m fun R => R ^ q)
    (h₂ : TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) L₂ fun R => R ^ r)
    (hkg : ∀ R, 2 ≤ R → KG (jointSiteSites b) (jointSiteSites b) (fun _ : Unit => 1) fun _ => m R)
    {th : ℝ → JSite → JSite → JSite → JSite → ℝ} (hth : ThOk b (fun R => L * R⁻¹) 6 th)
    (hB : ∀ R, 2 ≤ R → ∃ B, ∀ e x y z, |th R e x y z| ≤ B * (1 + enorm4 ((jointSiteSites b).pos e - (jointSiteSites b).pos x))) :
    OR fun R => CG b (.inl 1) w1 (T2 V V' (kap (th R) J₁ J₂ (m R)) (L₁ R) (L₂ R)) 2 := by
  obtain ⟨-, C, hC⟩ := tv7_i hTV hb hX hV hV' j₁ j₂ h₁ hm h₂ hkg (fun R hR => mul_nonneg hL (inv_nonneg.2 (by linarith))) hth hB
  exact or_sz hL hp hC

end Graph

end YMFlow.M3.Proofs.Compare
