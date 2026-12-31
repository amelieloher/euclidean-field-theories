module

public import YMFlow.M456.Statements.Local
public import YMFlow.M1.Statements.Energy
public import YMFlow.M456.Proofs.Sixth.Steps
public import YMFlow.M456.Proofs.Sixth.Norm
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.OneStep.OneStep05

/-!
# x.sixth: the deterministic claims (13:195-211)

On a torus of side `L > 4r`, for the cube `Y_r` around the root `z`: TreeGauge's loop form of `U^♮ = g_UU` on
the links of the cube (`rf_loop`) identifies `U^♮` at `z + e` with the loop holonomy `W(e) = U[z,·]`-loop of the
link `e` of `ℤ⁴`, which is one on the tree; the generic decomposition (`Steps.decomp`) then gives the product
formula, and the same lemma for the additive group gives `W_0`. Covariance and the independence of `r` are
TreeGauge's clauses; `|Z_p| ≤ α^{1/2}|U(p)|` is `|pr V| ≤ |V|` (`Norm`) and conjugation invariance.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.Sixth

open YMFlow YMFlow.M456

variable {N : ℕ} {L : ℕ+}

/-- The loop holonomy `U[z,z+y] U(z+y,i) U[z,z+y+e_i]⁻¹` of the link `(y,i)` of `ℤ⁴` placed at the root `z`. -/
def Wl (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) : Link ℤ → SU N := fun f => loopHol U z f.1 f.2

private theorem treeOne_Wl (U : Field (Torus L) (SU N)) (z : Pt (Torus L)) : TreeOne (Wl U z) :=
  fun y i hy => loopHol_tree U z y i hy

private theorem inCubeT_of (z : Pt (Torus L)) {r : ℕ} {y : Pt ℤ} (hy : InCube 0 r y) :
    InCubeT z r (z + proj L y) :=
  ⟨y, fun α => by simpa using hy α, rfl⟩

/-- A link of the box `[-r,r]⁴` placed at `z` is a link of the cube of the torus. -/
theorem linkOfCube (z : Pt (Torus L)) {r : ℕ} {e : Link ℤ} (he : InBox r e) :
    LinkOfCubeT z r (linkAt z e) := by
  refine ⟨inCubeT_of z he.1, ?_⟩
  have h : (linkAt z e).tgt = z + proj L e.tgt := by
    simp [linkAt, Link.tgt, YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, add_assoc]
  rw [h]
  exact inCubeT_of z he.2

theorem inBox_mono {r r' : ℕ} (h : r ≤ r') {e : Link ℤ} (he : InBox r e) : InBox r' e := by
  have hr : (r : ℤ) ≤ r' := by exact_mod_cast h
  exact ⟨fun α => (he.1 α).trans hr, fun α => (he.2 α).trans hr⟩

private theorem valMinAbs_cast {r : ℕ} (hL : 4 * r < (L : ℕ)) {t : ℤ} (ht : |t| ≤ r) :
    ((t : Torus L)).valMinAbs = t := by
  rw [abs_le] at ht
  exact YMFlow.Lib.Torus.valMinAbs_intCast_of_mem t (by omega) (by omega)

/-- `U^♮` at the link `z + e` of the cube is the loop holonomy of `e` (TreeGauge, clause 3 of `TStmt`). -/
theorem rf_loop (hT : TreeGauge.TStmt N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r) (hL : 4 * r < (L : ℕ))
    (U : Field (Torus L) (SU N)) {e : Link ℤ} (he : InBox r e) :
    rootedField z r U (linkAt z e) = Wl U z e := by
  have h := (hT L z r hr hL).2.2.1 U (linkAt z e) (linkOfCube z he)
  have hv : (fun α => ((linkAt z e).1 α - z α).valMinAbs) = e.1 := by
    funext α
    simp only [linkAt, Pi.add_apply, add_sub_cancel_left, proj]
    exact valMinAbs_cast hL (by simpa using he.1 α)
  rw [hv] at h
  exact h

theorem links_plaqAt (z : Pt (Torus L)) (q : Plaq ℤ) (k : Fin 4) :
    (plaqAt z q).links k = linkAt z (q.links k) := by
  fin_cases k <;>
    simp [Plaq.links, plaqAt, linkAt, YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_unit, add_assoc]

theorem hol_eq_links {R : Type} [CommRing R] (V : Field R (SU N)) (p : Plaq R) :
    hol V p = V (p.links 0) * V (p.links 1) * (V (p.links 2))⁻¹ * (V (p.links 3))⁻¹ := rfl

theorem hol_conj_of {R : Type} [CommRing R] {V V' : Field R (SU N)} {p : Plaq R} (a : SU N)
    (h : ∀ k, V' (p.links k) = a * V (p.links k) * a⁻¹) : hol V' p = a * hol V p * a⁻¹ := by
  rw [hol_eq_links, hol_eq_links, h 0, h 1, h 2, h 3]
  group

theorem hol_congr_of {R : Type} [CommRing R] {V V' : Field R (SU N)} {p : Plaq R}
    (h : ∀ k, V' (p.links k) = V (p.links k)) : hol V' p = hol V p := by
  rw [hol_eq_links, hol_eq_links, h 0, h 1, h 2, h 3]

/-- `U^♮(z + q) = holG W q` for a plaquette `q` of the box. -/
theorem hol_plaqAt_eq (hT : TreeGauge.TStmt N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) (U : Field (Torus L) (SU N)) {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) :
    hol (rootedField z r U) (plaqAt z q) = holG (Wl U z) q := by
  rw [hol_eq_links]
  simp only [links_plaqAt, rf_loop hT hr hL U (hq _)]
  rfl

theorem plaqWithinT (z : Pt (Torus L)) {r : ℕ} {q : Plaq ℤ} (hq : PlaqWithin (InCube 0 r) q) :
    PlaqWithin (InCubeT z r) (plaqAt z q) := fun k => by
  rw [links_plaqAt]
  exact linkOfCube z (hq k)

private theorem coe_conj (a b : SU N) :
    ((a * b * a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) =
      (a : Matrix (Fin N) (Fin N) ℂ) * b * star (a : Matrix (Fin N) (Fin N) ℂ) := rfl

/-- `|pr V| ≤ |V|`, also for `N = 0`. -/
theorem norm_skewPart_le' (V : SU N) : ‖skewPart (V : Matrix (Fin N) (Fin N) ℂ)‖ ≤ absSU V := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have h0 := YMFlow.Lib.SUChart.lie_norm_sq_F2_6 (skewPart (V : Matrix (Fin 0) (Fin 0) ℂ))
    simp only [Nat.cast_zero, div_zero] at h0
    have : ‖skewPart (V : Matrix (Fin 0) (Fin 0) ℂ)‖ = 0 := by
      nlinarith [norm_nonneg (skewPart (V : Matrix (Fin 0) (Fin 0) ℂ))]
    rw [this]
    exact Real.sqrt_nonneg _
  · exact norm_skewPart_le h V

private theorem rootedLink_conj (hT : TreeGauge.TStmt N) {z : Pt (Torus L)} {r : ℕ} (hr : 1 ≤ r)
    (hL : 4 * r < (L : ℕ)) (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) {e : Link ℤ}
    (he : InBox r e) :
    rootedField z r (gaugeAct g U) (linkAt z e) = g z * rootedField z r U (linkAt z e) * (g z)⁻¹ :=
  (hT L z r hr hL).2.2.2.1 g U _ (linkOfCube z he)

private theorem curl_eq_curlTest (q : Plaq ℤ) (e' : Link ℤ) : curl (unitField e') q = curlTest q e' := by
  rw [YMFlow.Lib.Torus.curlTest_apply, YMFlow.Lib.OneStep.curl_unitField_eq, Fin.sum_univ_four]
  simp only [plaqSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  split_ifs <;> norm_num

private theorem toAdd_prod_map {α : Type} (l : List α) (f : α → Multiplicative ℝ) :
    Multiplicative.toAdd ((l.map f).prod) = (l.map fun a => Multiplicative.toAdd (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [toAdd_mul, ih]

/-- `(𝒲_0A)_e = Σ_s ε_s (curl A)(p_s)` on the coefficients of `W0Kern` (13:210). -/
theorem w0Kern_eq (e e' : Link ℤ) :
    W0Kern e e' =
      ((rootSteps (∑ k, (e.1 k).natAbs) e.1 e.2).map fun s => (s.2 : ℝ) * curlTest s.1 e').sum := by
  set Um : Link ℤ → Multiplicative ℝ := fun f => Multiplicative.ofAdd (unitField e' f) with hUm
  set Wm : Link ℤ → Multiplicative ℝ := fun f => loopHol Um 0 f.1 f.2 with hWm
  have hW : TreeOne Wm := fun y i hy => loopHol_tree Um 0 y i hy
  have h1 : W0Kern e e' = Multiplicative.toAdd (Wm (e.1, e.2)) := rfl
  set φ : Pt ℤ → ℝ := fun y => Multiplicative.toAdd (pathProd Um 0 y) with hφ
  have hl : ∀ y k, Multiplicative.toAdd (Wm (y, k)) = φ y + unitField e' (y, k) - φ (y + unit k) := by
    intro y k
    simp only [hWm, loopHol, toAdd_mul, toAdd_inv, hUm, toAdd_ofAdd, hφ, Int.cast_id, zero_add]
    abel
  have hhol : ∀ q : Plaq ℤ, Multiplicative.toAdd (holG Wm q) = curlTest q e' := by
    intro q
    rw [← curl_eq_curlTest]
    simp only [holG, toAdd_mul, toAdd_inv, hl, curl]
    rw [add_right_comm q.1 (unit q.2.1.2) (unit q.2.1.1)]
    abel
  rw [h1, decomp Wm hW _ e.1 e.2 le_rfl, toAdd_prod_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [toAdd_zpow, hhol, zsmul_eq_mul]

/-- **TreeClaims** of x.sixth. -/
theorem treeClaims (hTG : TreeGauge.Stmt N) : M456.Sixth.TreeClaims N := by
  have hT := hTG.2.1
  refine ⟨fun L z r hr hL => ⟨?_, ?_, ?_, ?_, ?_⟩, w0Kern_eq⟩
  · intro α g U e he
    simp only [rootedLink]
    rw [rootedLink_conj hT hr hL g U he, coe_conj, skewPart_conj, YMFlow.Lib.SUChart.adSU_smul]
  · intro α g U q hq
    simp only [rootedPlaq]
    rw [hol_conj_of (V := rootedField z r U) (V' := rootedField z r (gaugeAct g U))
      (p := plaqAt z q) (g z) fun k => by
      rw [links_plaqAt]; exact rootedLink_conj hT hr hL g U (hq k)]
    rw [coe_conj, skewPart_conj, YMFlow.Lib.SUChart.adSU_smul]
  · intro r' α U hrr hL'
    have hr' : 1 ≤ r' := hr.trans hrr
    have hlink : ∀ e : Link ℤ, InBox r e →
        rootedField z r' U (linkAt z e) = rootedField z r U (linkAt z e) := fun e he => by
      rw [rf_loop hT hr' hL' U (inBox_mono hrr he), rf_loop hT hr hL U he]
    refine ⟨fun e he => by simp only [rootedLink, hlink e he], fun q hq => ?_⟩
    simp only [rootedPlaq]
    rw [hol_congr_of (V := rootedField z r U) (V' := rootedField z r' U) (p := plaqAt z q)
      fun k => by rw [links_plaqAt]; exact hlink _ (hq k)]
  · intro α _ U q _
    simp only [rootedPlaq]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    refine (norm_skewPart_le' _).trans (le_of_eq ?_)
    rw [rootedField, YMFlow.Lib.Misc.hol_gaugeAct, YMFlow.Lib.Haar.absSU_conj]
  · intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [rootDecomp, List.length_map]
      refine (length_le _ _ _).trans ?_
      have h1 := he.1 1
      have h2 := he.1 2
      have h3 := he.1 3
      simp only [Pi.zero_apply, sub_zero, abs_le] at h1 h2 h3
      omega
    · intro s hs
      rw [rootDecomp, List.mem_map] at hs
      obtain ⟨q, hq, rfl⟩ := hs
      obtain ⟨hw, hsign⟩ := steps_within r _ e.1 e.2 he.1 he.2 q hq
      exact ⟨plaqWithinT z hw, hsign⟩
    · intro U
      rw [rf_loop hT hr hL U he, show Wl U z e = Wl U z (e.1, e.2) from rfl,
        decomp _ (treeOne_Wl U z) _ e.1 e.2 le_rfl, rootDecomp, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      have hw := (steps_within r _ e.1 e.2 he.1 he.2 q hq).1
      change holG (Wl U z) q.1 ^ q.2 = hol (rootedField z r U) (plaqAt z q.1) ^ q.2
      rw [hol_plaqAt_eq hT hr hL U hw]

end YMFlow.M456.Proofs.Sixth
