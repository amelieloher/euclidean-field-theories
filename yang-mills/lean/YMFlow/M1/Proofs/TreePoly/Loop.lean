module

public import YMFlow.M1.Proofs.TreePoly.Norm
public import YMFlow.M1.Statements.Energy

/-!
# TreePoly, Steps 2 and 3: the loops of the links of the box

`LoopStmt` (Statement 5.13) gives the loop of a link as a list of signed links; `𝒲_0(A)_e` is the sum and
`(g_V V)_e` the ordered product of the exponentials along it.
-/

public section

noncomputable section

namespace YMFlow.M1.TreePoly

open YMFlow

variable {N : ℕ}

/-- `±A_f` for a signed link `f = (e, b)`. -/
def w1 (A : Field ℤ (Lie N)) (f : Link ℤ × Bool) : Lie N := if f.2 then A f.1 else -(A f.1)

theorem norm_w1 (A : Field ℤ (Lie N)) (f : Link ℤ × Bool) : ‖w1 A f‖ = ‖A f.1‖ := by
  unfold w1; split_ifs <;> simp

theorem toAdd_list_prod' {G : Type*} [AddCommGroup G] :
    ∀ l : List (Multiplicative G), (l.prod).toAdd = (l.map Multiplicative.toAdd).sum
  | [] => rfl
  | a :: l => by
    simp only [List.prod_cons, List.map_cons, List.sum_cons, toAdd_mul]
    rw [toAdd_list_prod' l]

/-- `𝒲_0(A)_e` is the sum of `±A_f` along the loop list. -/
theorem W0_eq_sum (l : List (Link ℤ × Bool)) (A : Field ℤ (Lie N)) (z : Pt ℤ) (i : Dir)
    (h : ∀ (G : Type) [Group G] (U : Link ℤ → G),
      loopHol U 0 z i = (l.map fun f => if f.2 then U f.1 else (U f.1)⁻¹).prod) :
    Multiplicative.toAdd (loopHol (fun e => Multiplicative.ofAdd (A e)) 0 z i) =
      (l.map (w1 A)).sum := by
  rw [h (Multiplicative (Lie N)) (fun e => Multiplicative.ofAdd (A e)), toAdd_list_prod',
    List.map_map]
  congr 1

/-- The exponentials along the loop list. -/
theorem loopHol_exp (l : List (Link ℤ × Bool)) (A : Field ℤ (Lie N)) (s : ℝ) :
    (l.map fun f => if f.2 then expField (s • A) f.1 else (expField (s • A) f.1)⁻¹).prod =
      ((l.map fun f => s • w1 A f).map expSU).prod := by
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun f _ => ?_
  unfold w1
  by_cases hf : f.2
  · simp [hf, expField]
  · simp [hf, expField, ← expSU_neg]

theorem sum_norm_smul_w1 (l : List (Link ℤ × Bool)) (A : Field ℤ (Lie N)) (s rA : ℝ) (hs : 0 ≤ s)
    (hA : ∀ e, ‖A e‖ ≤ rA) :
    (((l.map fun f => s • w1 A f).map norm).sum) ≤ l.length * (s * rA) := by
  rw [List.map_map]
  have : ∀ f ∈ l, ((norm ∘ fun f => s • w1 A f) f) ≤ s * rA := by
    intro f _
    simp only [Function.comp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, norm_w1]
    exact mul_le_mul_of_nonneg_left (hA _) hs
  have h := List.sum_le_card_nsmul (l.map (norm ∘ fun f => s • w1 A f)) (s * rA) (by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact this f hf)
  simpa [nsmul_eq_mul] using h

theorem sum_norm_w1 (l : List (Link ℤ × Bool)) (A : Field ℤ (Lie N)) (rA : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ rA) : ‖(l.map (w1 A)).sum‖ ≤ l.length * rA := by
  have h1 := norm_list_sum_le' (l.map (w1 A))
  rw [List.map_map] at h1
  have h2 := List.sum_le_card_nsmul (l.map (norm ∘ w1 A)) rA (by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    simpa [norm_w1] using hA f.1)
  simp only [List.length_map, nsmul_eq_mul] at h2
  exact h1.trans h2

/-! ## Cubes -/

theorem inCube_mono {o : Pt ℤ} {r r' : ℕ} {z : Pt ℤ} (h : InCube o r z) (hr : r ≤ r') :
    InCube o r' z := fun α => (h α).trans (by exact_mod_cast hr)

theorem inCube_pdist (z : Pt ℤ) : InCube 0 (pdist z 0) z := by
  intro α
  have h : CoordAbs.cabs ((z - 0) α) ≤ pdist z 0 :=
    Finset.le_sup (f := fun i => CoordAbs.cabs ((z - 0) i)) (Finset.mem_univ α)
  have h2 : (z α - (0 : Pt ℤ) α).natAbs ≤ pdist z 0 := h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2

theorem inCube_add_unit {r : ℕ} {z : Pt ℤ} (h : InCube 0 r z) (i : Dir) :
    InCube 0 (r + 1) (z + unit i) := by
  intro α
  have h1 := h α
  have h2 : |(unit i : Pt ℤ) α| ≤ 1 := by
    simp only [unit, Pi.single_apply]
    split_ifs <;> simp
  have h3 : |(z + (unit i : Pt ℤ)) α - (0 : Pt ℤ) α| ≤
      |z α - (0 : Pt ℤ) α| + |(unit i : Pt ℤ) α| := by
    simp only [Pi.add_apply, Pi.zero_apply, sub_zero]
    exact abs_add_le _ _
  push_cast
  linarith

theorem le_pdist_of_not_inBox {R : ℕ} {e : Link ℤ} (h : ¬ InBox R e) : R ≤ pdist e.1 0 := by
  by_contra hlt
  push Not at hlt
  refine h ⟨inCube_mono (inCube_pdist e.1) hlt.le, ?_⟩
  exact inCube_mono (inCube_add_unit (inCube_pdist e.1) e.2) hlt

/-! ## The loop of a link -/

theorem link_W0_le (hL : TreeGauge.LoopStmt) (A : Field ℤ (Lie N)) (rA : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ rA) (e : Link ℤ) : ‖W0 A e‖ ≤ (8 * pdist e.1 0 + 9) * rA := by
  obtain ⟨l, -, hl, -, hprod⟩ := hL 0 (pdist e.1 0 + 1) (by omega) e.1 e.2
    (inCube_mono (inCube_pdist _) (by omega)) (inCube_add_unit (inCube_pdist _) _)
  have h1 : W0 A e = (l.map (w1 A)).sum := W0_eq_sum l A e.1 e.2 hprod
  rw [h1]
  refine (sum_norm_w1 l A rA hA).trans ?_
  have : (l.length : ℝ) ≤ 8 * pdist e.1 0 + 9 := by exact_mod_cast hl _ (inCube_pdist _)
  have h0 : 0 ≤ rA := (norm_nonneg _).trans (hA 0)
  gcongr

/-- Step 3 of the note (note:1804): for a link of the box. -/
theorem link_est (hL : TreeGauge.LoopStmt) {c₁ c' C₁ : ℝ} (hC : 0 ≤ C₁)
    (hstep : ∀ ws : List (Lie N), (ws.map norm).sum ≤ c' → absSU (ws.map expSU).prod < c₁ ∧
      ‖logSU (ws.map expSU).prod - ws.sum‖ ≤ C₁ * (ws.map norm).sum ^ 2)
    (R : ℕ) (hR : 1 ≤ R) (rA : ℝ) (hrA : 1 ≤ rA) (A : Field ℤ (Lie N)) (hA : ∀ e, ‖A e‖ ≤ rA)
    (s : ℝ) (hs : 0 < s) (hsc : 9 * (s * (R * rA)) ≤ c') (e : Link ℤ) (he : InBox R e) :
    absSU (loopHol (expField (s • A)) 0 e.1 e.2) < c₁ ∧ ‖W0 A e‖ ≤ 9 * (R * rA) ∧
      ‖Wlog s c₁ A e - W0 A e‖ ≤ 81 * C₁ * s * (R * rA) ^ 2 := by
  obtain ⟨l, hl8, -, -, hprod⟩ := hL 0 R hR e.1 e.2 he.1 he.2
  set ws := l.map fun f => s • w1 A f with hws
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hx : 0 ≤ (R : ℝ) * rA := by positivity
  have hσ : (ws.map norm).sum ≤ 9 * (s * (R * rA)) := by
    refine (sum_norm_smul_w1 l A s rA hs.le hA).trans ?_
    have h9 : (l.length : ℝ) ≤ 9 * R := by
      have : l.length ≤ 9 * R := by omega
      exact_mod_cast this
    calc (l.length : ℝ) * (s * rA) ≤ (9 * R) * (s * rA) := by gcongr
      _ = 9 * (s * (R * rA)) := by ring
  have hV : loopHol (expField (s • A)) 0 e.1 e.2 = (ws.map expSU).prod := by
    rw [hprod (SU N) (expField (s • A)), loopHol_exp]
  obtain ⟨habs, hlog⟩ := hstep ws (hσ.trans hsc)
  rw [← hV] at habs
  have hW0 : W0 A e = (l.map (w1 A)).sum := W0_eq_sum l A e.1 e.2 hprod
  have hsW : ws.sum = s • W0 A e := by
    rw [hW0, List.smul_sum, List.map_map]
    rfl
  have hW0' : W0 A e = s⁻¹ • ws.sum := by
    rw [hsW, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hWl : Wlog s c₁ A e = s⁻¹ • logSU (ws.map expSU).prod := by
    unfold Wlog
    rw [if_pos habs, hV]
  have hsigma : (ws.map norm).sum ^ 2 ≤ (9 * (s * (R * rA))) ^ 2 := by
    have : 0 ≤ (ws.map norm).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg a)
    gcongr
  refine ⟨habs, ?_, ?_⟩
  · rw [hW0', norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    have h1 := norm_list_sum_le' ws
    calc s⁻¹ * ‖ws.sum‖ ≤ s⁻¹ * (9 * (s * (R * rA))) := by gcongr; exact h1.trans hσ
      _ = 9 * (R * rA) := by field_simp
  · rw [hWl, hW0', ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
    calc s⁻¹ * ‖logSU (ws.map expSU).prod - ws.sum‖ ≤ s⁻¹ * (C₁ * (9 * (s * (R * rA))) ^ 2) := by
          gcongr
          exact hlog.trans (mul_le_mul_of_nonneg_left hsigma hC)
      _ = 81 * C₁ * s * (R * rA) ^ 2 := by field_simp; ring

end YMFlow.M1.TreePoly

end
