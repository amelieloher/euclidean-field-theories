module

public import SigmaModel.Proofs.Exp.LocalTerms.LocalRows
public import SigmaModel.Proofs.Exp.LocalTerms.LocalSite
public import SigmaModel.Proofs.Exp.LocalTerms.Scales

/-! # Local exponent bounds, including the stationary squares (L1592–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Classical Matrix
open SquareNormal ExpCentreMean

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

theorem local_jet_estimate (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {m : ℕ} {K C J : ℝ} (hK : 16 ≤ K) (hC : 1 ≤ C) (hJ : 1 ≤ J)
    (hKgeom : 10 * (X.g.side + 1 : ℝ) ≤ K)
    (hKc : 1 ≤ X.Kc) (hscale : X.toStepData.IsLarge 2 K)
    (hKjac : 16 * ((9 : ℝ) ^ 8 * (2 ^ 8 * (9 : ℝ) ^ 16 *
      (C * (3 * X.Kc + 2)) ^ 2)) ≤ K)
    (hrelative : ∀ (G : Type) (V : Config G n) (x : G) (a : Amb n) (u B : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → ‖(V x : Amb n) - a‖ ≤ B →
      JetAt 8 u (fun v => (v x : Amb n) - a) V (C * B))
    (hlog : ∀ (V : Config G' n) (f : Config G' n → ℝ) (u b : ℝ),
      0 < b → 9 ^ 8 * b ≤ 1 / 2 → JetAt 8 u (fun v => f v - 1) V b →
      JetAt 8 u (fun v => Real.log (f v)) V (J * b))
    (hSquare : ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ x ∈ X.fixed s.B s.m, X.T.blockOf X.g X.T' x ∈ U →
          X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2) →
        ∀ h ∈ X.rows s.B s.m, X.IsRowAt h o →
          JetAt 8 X.u' (fun V => X.rowRest {s with V := V} h) s.V (K * X.big ^ m * X.u ^ 4))
    (hFar : ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      U ⊆ s.B → X.IsGood s U → ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) →
        ∀ h, X.IsRowAt h o → JetAt 8 X.u' (fun V => X.resid {s with V := V} h) s.V
          (K * X.big ^ m * (X.u ^ 2 + Real.exp (-(X.M : ℝ) / K))))
    (hTerms : ∀ (s : StepState n G G') (o : G'),
      let U := wide X.g X.T' X.M 1 {o}
      let ρ := K * X.big ^ m * (X.u ^ 4 + Real.exp (-(X.M : ℝ) / K))
      U ⊆ s.B → X.IsGood s U → X.IsSmall s U →
        (∀ f : X.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o ≠ 0 →
          JetAt 8 X.u' (fun V => X.bondFar {s with V := V} f) s.V ρ) ∧
        ∀ y : X.T'.plaquettesIn s.B, cornerWeight X.T' y.1 o ≠ 0 →
          JetAt 8 X.u' (fun V => X.plaquetteFar {s with V := V} y) s.V ρ)
    (s : StepState n G G') (o : G')
    (hB : X.supp (.term .loc o ∅ 0) ⊆ s.B)
    (hGood : X.IsGood s (X.supp (.term .loc o ∅ 0)))
    (hSmall : X.IsSmall s (wide X.g X.T' X.M 10 {o})) :
    JetAt 8 X.u' (fun V => X.locExp {s with V := V} o) s.V
      ((17 * (8 * X.g.block.card + 9) * (1 + 2 * (2 ^ 8 * (9 : ℝ) ^ 16)) * K ^ 2 +
        4 * X.g.block.card * J * (2 ^ 8 * (9 : ℝ) ^ 16) * (C * (3 * X.Kc + 2)) ^ 2) *
        X.big ^ (2 * m + 4) * X.eps ^ 2) := by
  let U := wide X.g X.T' X.M 1 {o}
  let B := K * X.big ^ m
  let E := Real.exp (-(X.M : ℝ) / K)
  let R : ℝ := 2 ^ 8 * 9 ^ 16
  let A := (1 + 2 * R) * B ^ 2 * (X.u ^ 4 + E)
  let Z := J * R * (C * (3 * X.Kc + 2)) ^ 2
  have hB₀ : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hscale.normal.big)
  have hE : E ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith))
  have hE₀ : 0 ≤ E := Real.exp_nonneg _
  have hA : 0 ≤ A := by dsimp [A, R]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z, R]; positivity
  have hU : U ⊆ X.supp (.term .loc o ∅ 0) := by
    rw [local_support X]
    exact wide_mono X (by norm_num) Finset.Subset.rfl
  have hUB := hU.trans hB
  have hUG : X.IsGood s U := by
    intro f hf hn
    have hf' := Finset.mem_filter.mp hf
    exact hGood f (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hU ((Finset.mem_product.mp hf'.1).1), Finset.mem_univ _⟩, hU hf'.2⟩) hn
  have hUS : X.IsSmall s U := by
    intro x hx hxo
    exact hSmall x hx (wide_mono X (by norm_num) Finset.Subset.rfl hxo)
  have hgeom := hKgeom.trans hscale.range.1
  have hsmall := local_small X.toStepData hK (J := (9:ℝ)^8 * (R * (C * (3 * X.Kc + 2))^2))
    (by positivity) hKjac hscale
  have hRbound : B * X.u ^ 4 + R * (B * (X.u ^ 2 + E)) ^ 2 ≤ A := by
    have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB₀ (by decide)
    have hE2 : E ^ 2 ≤ E := by nlinarith [mul_nonneg hE₀ (sub_nonneg.mpr hE)]
    have hsq : (X.u ^ 2 + E) ^ 2 ≤ 2 * (X.u ^ 4 + E) := by
      nlinarith [sq_nonneg (X.u ^ 2 - E)]
    calc
      _ ≤ B ^ 2 * (X.u ^ 4 + E) + R * (B ^ 2 * (2 * (X.u ^ 4 + E))) := by
        gcongr
        · exact le_add_of_nonneg_right hE₀
        · rw [mul_pow]
          gcongr
      _ = _ := by dsimp [A]; ring
  have hDbound : B * (X.u ^ 4 + E) ≤ A := by
    have hb : B ≤ B ^ 2 := le_self_pow₀ hB₀ (by decide)
    calc
      _ ≤ B ^ 2 * (X.u ^ 4 + E) := by gcongr
      _ ≤ _ := by dsimp [A]; nlinarith [show 0 ≤ R * B ^ 2 * (X.u ^ 4 + E) by positivity]
  have hrow (h : RowOf G ⊕ G') (ho : X.IsRowAt h o)
      (hmem : ¬ X.Near s.m 5 (affinePlace X h) → h ∈ X.rows s.B s.m) :
      JetAt 8 X.u' (fun V => X.rowFar {s with V := V} h) s.V A :=
    jet_mono (row_far_jet X s hg hc hgeom ho hmem (by positivity) (by positivity)
      (fun hh hm => hSquare s o hUB hUG hUS hh h hm ho)
      (fun hn => hFar s o hUB hUG hn h ho)) hRbound
  have hT := hTerms s o hUB hUG hUS
  have hu := hscale.ratioU
  have hjac (x : G) (hx : x ∈ X.free s.B s.m) (hxo : X.T.blockOf X.g X.T' x = o) :
      JetAt 8 X.u' (fun V => X.beyond s.m 14 (X.T.sitePlace x)
        (Real.log (inner ℝ (X.parent V x : Amb n) (s.q x)))) s.V (Z * X.u ^ 2) := by
    by_cases hn : X.Near s.m 14 (X.T.sitePlace x)
    · simpa [StepOn.beyond, hn] using jet_mono
        (jet_const (G := G') (r := 8) (u := X.u') (V := s.V) (0 : ℝ))
        (by simpa using mul_nonneg hZ (sq_nonneg X.u))
    · have hm : o ∈ wide X.g X.T' X.M 10 {o} :=
        Finset.mem_biUnion.mpr ⟨o, by simp, mem_ball_of_dist X.T' (by
          rw [ObsLoads.graphDist_self, Nat.cast_zero]
          positivity)⟩
      have hh := hSmall x hx (by rw [hxo]; exact hm)
      have hs' : (9 : ℝ)^8 * (R * (C * ((3 * X.Kc + 2) * X.u))^2) ≤ 1/2 := by
        convert hsmall.2 using 1
        ring
      have h := jacobian_jet X s C J hC hJ hrelative hlog hu.1 hu.2.1 hu.2.2 hsmall.1
        hKc hh hs'
      simp only [StepOn.beyond, hn, ite_false]
      convert h using 1
      dsimp [Z, R]
      ring
  have hj := local_sum_jet X s hg hc o hA hA (mul_nonneg hZ (sq_nonneg _))
    (zero_le_one.trans hscale.normal.strength)
    (fun e he i hw => hrow (.inl (i,e)) (fine_weight_row X e o i hw)
      (fine_row_mem X s e he i))
    (fun ho => hrow (.inr o) rfl (block_row_mem X s o ho))
    (fun f hf => jet_mono (hT.1 f hf) hDbound)
    (fun y hy => jet_mono (hT.2 y hy) hDbound) hjac
  apply jet_mono hj
  obtain ⟨he, hp, hM, hbe, hu2, hu4⟩ := local_scale X.toStepData (by linarith) hscale
  have hpow : X.big ^ 2 ≤ X.big ^ (2 * m + 4) := pow_le_pow_right₀ hscale.normal.big (by omega)
  calc
    _ = (8 * X.g.block.card + 9) * (1 + 2 * R) * B ^ 2 *
        (X.b * (X.u ^ 4 + E)) + X.g.block.card * Z * X.u ^ 2 := by dsimp [A]; ring
    _ ≤ (8 * X.g.block.card + 9) * (1 + 2 * R) * B ^ 2 *
        (17 * X.big ^ 4 * X.eps ^ 2) + X.g.block.card * Z *
        (4 * X.big ^ 2 * X.eps ^ 2) := by gcongr
    _ ≤ (8 * X.g.block.card + 9) * (1 + 2 * R) * B ^ 2 *
        (17 * X.big ^ 4 * X.eps ^ 2) + X.g.block.card * Z *
        (4 * X.big ^ (2 * m + 4) * X.eps ^ 2) := by gcongr
    _ = _ := by dsimp [B, Z, R]; rw [pow_add, pow_mul]; ring

end SigmaModel.ExpLocalTerms
