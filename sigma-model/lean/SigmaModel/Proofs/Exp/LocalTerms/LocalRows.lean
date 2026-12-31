module

public import SigmaModel.Proofs.Exp.LocalTerms.LocalGeometry
public import SigmaModel.Proofs.Exp.LocalTerms.Jacobian
public import SigmaModel.Proofs.Exp.LocalTerms.LocalSums
public import SigmaModel.Statements.Exp.Prediction

/-! # Fourth-order energy terms and the graph Jacobian (L1592–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical Matrix
open ExpCentreMean SquareNormal

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem row_far_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlarge : 10 * (X.g.side + 1 : ℝ) ≤ X.M) {o : G'} {h : RowOf G ⊕ G'}
    (ho : X.IsRowAt h o)
    (hmem : ¬ X.Near s.m 5 (affinePlace X h) → h ∈ X.rows s.B s.m)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hrest : (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈
        wide X.g X.T' X.M 1 {o} → X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
      h ∈ X.rows s.B s.m →
      JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V A)
    (hres : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
      JetAt 8 X.u' (fun V => X.resid {s with V := V} h) s.V D) :
    JetAt 8 X.u' (fun V => X.rowFar {s with V := V} h) s.V
      (A + 2 ^ 8 * (9 : ℝ) ^ 16 * D ^ 2) := by
  have hrest' : JetAt 8 X.u' (fun V => X.beyond s.m 5 (affinePlace X h)
      (X.rowRest {s with V := V} h)) s.V A := by
    by_cases hn : X.Near s.m 5 (affinePlace X h)
    · simpa [StepOn.beyond, hn] using jet_mono
        (jet_const (G := G') (r := 8) (u := X.u') (V := s.V) (0 : ℝ)) (by simpa using hA)
    · simpa [StepOn.beyond, hn] using hrest (fun x hx hy =>
        False.elim (fixed_absent X s hg hc hlarge ho hn hx hy)) (hmem hn)
  have hres' : JetAt 8 X.u' (fun V => X.beyond s.m 8 (affinePlace X h)
      (X.rowStat {s with V := V} h)) s.V (2 ^ 8 * (9 : ℝ) ^ 16 * D ^ 2) := by
    by_cases hn : X.Near s.m 8 (affinePlace X h)
    · simpa [StepOn.beyond, hn] using jet_mono
        (jet_const (G := G') (r := 8) (u := X.u') (V := s.V) (0 : ℝ))
        (by simpa using (show 0 ≤ (2 : ℝ) ^ 8 * (9 : ℝ) ^ 16 * D ^ 2 by positivity))
    · have hn' : ¬ X.Near s.m 5 (affinePlace X h) := by
        intro hh
        obtain ⟨k,hk,hd⟩ := hh
        exact hn ⟨k,hk,hd.trans (by gcongr; norm_num)⟩
      have hR := hres (row_far_centre X s hg hc hlarge ho hn')
      have hj := jet_bilinear (innerSL ℝ (E := Amb n)) (norm_innerSL_le ℝ) hD hD hR hR
      have hj' := jet_smul hj (1 / 2)
      have hj'' : JetAt 8 X.u' (fun V => X.beyond s.m 8 (affinePlace X h)
          (X.rowStat {s with V := V} h)) s.V (2 ^ 8 * (9 : ℝ) ^ 16 * D ^ 2 / 2) := by
        convert hj' using 1
        · funext V
          rw [StepOn.beyond, ite_eq_right hn, StepOn.rowStat]
          change ‖X.resid {s with V := V} h‖ ^ 2 / 2 =
            (1 / 2 : ℝ) * inner ℝ (X.resid {s with V := V} h) (X.resid {s with V := V} h)
          rw [real_inner_self_eq_norm_sq]
          ring
        · norm_num
          ring
      exact jet_mono hj'' (by nlinarith [show 0 ≤ (2 : ℝ)^8 * 9^16 * D^2 by positivity])
  exact jet_add hrest' hres'

theorem jacobian_jet (C J : ℝ)
    (hC : 1 ≤ C)
    (_hJ : 1 ≤ J)
    (hrelative : ∀ (G : Type) (V : Config G n) (x : G) (a : Amb n) (u B : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - a‖ ≤ B →
      JetAt 8 u (fun v => (v x : Amb n) - a) V (C * B))
    (hlog : ∀ (V : Config G' n) (f : Config G' n → ℝ) (u b : ℝ),
      0 < b → 9 ^ 8 * b ≤ 1 / 2 → JetAt 8 u (fun v => f v - 1) V b →
      JetAt 8 u (fun v => Real.log (f v)) V (J * b))
    {x : G} (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u)
    (hu1 : X.u' ≤ 1) (hKc : 1 ≤ X.Kc)
    (hsmall : ‖(s.q x : Amb n) - X.parent s.V x‖ ^ 2 ≤ (3 * X.Kc * X.u) ^ 2)
    (hsmall' : (9 : ℝ) ^ 8 * (2 ^ 8 * (9 : ℝ) ^ 16 *
      (C * ((3 * X.Kc + 2) * X.u)) ^ 2) ≤ 1 / 2) :
    JetAt 8 X.u' (fun V => Real.log (inner ℝ (X.parent V x : Amb n) (s.q x))) s.V
      (J * (2 ^ 8 * (9 : ℝ) ^ 16 * (C * ((3 * X.Kc + 2) * X.u)) ^ 2)) := by
  let B := (3 * X.Kc + 2) * X.u
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : X.u' ≤ B := by dsimp [B]; nlinarith
  have hchord : ‖(X.parent s.V x : Amb n) - s.q x‖ ≤ B := by
    rw [norm_sub_rev]
    have h := Real.sqrt_le_sqrt hsmall
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
    dsimp [B]
    linarith
  have hr := hrelative G' s.V (X.T.blockOf X.g X.T' x) (s.q x) X.u' B
    (hu.le.trans hu') hu1 hb hchord
  have hn := unit_normal_bound (s.q x) (f := fun V => X.parent V x)
    (show 0 ≤ C * B by positivity) hr
  have he (V : Config G' n) :
      inner ℝ (s.q x : Amb n) ((X.parent V x : Amb n) - s.q x) =
      inner ℝ (X.parent V x : Amb n) (s.q x) - 1 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (s.q x : Amb n)]
    simp
  simp only [he] at hn
  apply hlog _ _ _ _ (by positivity) hsmall'
  convert hn using 1
  dsimp [B]
  ring

end SigmaModel.ExpLocalTerms
