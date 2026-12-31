module

public import SigmaModel.Statements.Replace.Replacement
public import SigmaModel.Proofs.Replace.Annular.Trace
public import SigmaModel.Proofs.Replace.Annular.Increment
public import SigmaModel.Proofs.Replace.Boundary.Boundary
public import SigmaModel.Proofs.Replace.Boundary.QuadraticSaving
public import SigmaModel.Proofs.Replace.Growth.Growth

/-! # CompactReplacementAnnular (P2:L1406–1449).
The boundary, quadratic saving, growth, and energy increment estimates
give the two annular recurrences with a common additive error. -/

public section

namespace SigmaModel

open Compact Replace

namespace ReplacementAnnular

private theorem solve_recurrence {C B X Y t : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hY : 0 ≤ Y) (hXY : Y ≤ X)
    (hlin : Y ≤ C*(X-Y)+B*t)
    (hpow : Y ≤ C*((X-Y)^(1/2:ℝ)+(X-Y)^(3/5:ℝ))+B*t) :
    Y ≤ replacementPsi C X+B*t := by
  have hlin' : Y ≤ C*X/(1+C)+B*t := by
    have hp : 0 < 1+C := by positivity
    have hh : Y ≤ (C*X+B*t)/(1+C) := (le_div_iff₀ hp).mpr (by nlinarith)
    refine hh.trans ?_
    rw [add_div]
    have h : B*t/(1+C) ≤ B*t := div_le_self (by positivity) (by linarith)
    linarith
  have hpow' : Y ≤ C*(X^(1/2:ℝ)+X^(3/5:ℝ))+B*t := hpow.trans (by gcongr <;> linarith)
  unfold replacementPsi
  rcases le_total (C*X/(1+C)) (C*(X^(1/2:ℝ)+X^(3/5:ℝ))) with h|h
  · rw [min_eq_left h]
    exact hlin'
  · rw [min_eq_right h]
    exact hpow'

private theorem tolerance {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) :
    P.d.δ^20 ≤ scale (Replace.lambda P.d) P.u*P.u^(1/4:ℝ) := calc
  _ ≤ P.u^20 := by
    gcongr
    · exact (delta_pos H.localData.1).le
    · exact H.localData.2.2.1
  _ ≤ P.u^(1/4:ℝ) := by
    rw [← Real.rpow_natCast P.u 20]
    exact Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one (by norm_num)
  _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg H.u_pos.le _) H.scale_ge_one

private theorem normalize_saving {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) {m : ℕ} (hm : 2*l ≤ m) {v : Config (Site R R) 3}
    {a b D : ℝ} (ha : 0 < a)
    (hs : a*energy (Replace.lambda P.d) (Replace.ambient P.q)
        (insideBonds (ball P.x m)) ≤
      b*energy (Replace.lambda P.d) (Replace.ambient v) (insideBonds (ball P.x m)) +
        D*scale (Replace.lambda P.d) P.u*P.u^(1/4:ℝ)) :
    a*P.F l ≤ b*(energy (Replace.lambda P.d) (Replace.ambient v)
      (insideBonds (ball P.x m))/scale (Replace.lambda P.d) P.u)+D*P.u^(1/4:ℝ) := by
  let Λ := scale (Replace.lambda P.d) P.u
  have hΛ : 0 < Λ := by linarith [H.scale_ge_one]
  have hmono := annular_F_mono P H.localData (show l ≤ (m:ℝ) by linarith [H.l_ge_eight])
  have heq : P.F (m:ℝ) = energy (Replace.lambda P.d) (Replace.ambient P.q)
        (insideBonds (ball P.x m))/Λ := by
    simp [Problem.F, Replace.F, E, radius, Λ]
  rw [heq] at hmono
  have hh := mul_le_mul_of_nonneg_left hmono ha.le
  rw [← mul_div_assoc, le_div_iff₀ hΛ] at hh
  have hs' := hh.trans hs
  apply (le_of_mul_le_mul_right ?_ hΛ)
  change a*P.F l*Λ ≤ (b*(energy (Replace.lambda P.d) (Replace.ambient v)
    (insideBonds (ball P.x m))/Λ)+D*P.u^(1/4:ℝ))*Λ
  calc
    _ ≤ _ := hs'
    _ = _ := by
      change b*energy (Replace.lambda P.d) (Replace.ambient v)
        (insideBonds (ball P.x m)) + D*Λ*P.u^(1/4:ℝ) = _
      field_simp [hΛ.ne']

private theorem combine {a b C D X Y e t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (hY : 0 ≤ Y) (hXY : Y ≤ X)
    (hs : a*Y ≤ b*e+D*t)
    (hl : e ≤ 2*C*(X-Y)+2*C*t)
    (hp : e ≤ C*((X-Y)^(1/2:ℝ)+(X-Y)^(3/5:ℝ))+2*C*t) :
    Y ≤ replacementPsi (2*C*b/a) X+(2*C*b/a+D/a)*t := by
  have hcoef : 0 < 2*C*b/a := by positivity
  have herror : 0 ≤ 2*C*b/a+D/a := by positivity
  apply solve_recurrence hcoef herror ht hY hXY
  · apply (le_of_mul_le_mul_left ?_ ha)
    have hh := mul_le_mul_of_nonneg_left hl hb.le
    field_simp [ha.ne']
    nlinarith
  · apply (le_of_mul_le_mul_left ?_ ha)
    have hh := mul_le_mul_of_nonneg_left hp hb.le
    have hsum : 0 ≤ (X-Y)^(1/2:ℝ)+(X-Y)^(3/5:ℝ) := by positivity
    field_simp [ha.ne']
    nlinarith [mul_nonneg (show 0 ≤ C*b by positivity) hsum]

private theorem local_conclusion {R : ℕ} [NeZero R] {P : Problem R} {l M a b a' b' BT η η' I : ℝ}
    (H : AnnularData P l) {m : ℕ} {v : Config (Site R R) 3} (hf : Filled P m M v)
    (hm : 2*l ≤ m) (hm' : m ≤ 3*radius l) (hM : 10 < M) (ha' : 0 < a')
    (hb : 0 < b) (hb' : 0 < b') (hBT : 0 < BT) (hI : 0 < I)
    (htrace : boundaryPower P.q P.x m 2 + Replace.lambda P.d*boundaryPower P.q P.x m p +
      exteriorTail η P.q P.x m ≤
        BT*scale (Replace.lambda P.d) P.u*(P.F (4*l)-P.F l)/l+BT*Real.exp (-η'*l))
    (htail : l^2*Real.exp (-η'*l) ≤ 1)
    (hqsave : a*(∑ e ∈ insideBonds (ball P.x m), chord P.q e^2) -
      b*(∑ e ∈ insideBonds (ball P.x m), chord v e^2) - b*exteriorTail η P.q P.x m ≤
      spinQuadratic P.K P.q-spinQuadratic P.K v)
    (hgq : ∀ z : Amb 3, a'*W (Replace.lambda P.d) ‖z‖ ≤ Xi P.d (2*a) z)
    (hgv : ∀ z : Amb 3, Xi P.d (2*b) z ≤ b'*W (Replace.lambda P.d) ‖z‖)
    (hrem : |remainder P.K P.U v-remainder P.K P.U P.q| ≤
      (1+2*I)*scale (Replace.lambda P.d) P.u*P.u^(1/4:ℝ))
    (hno' : spinEnergy P.d P.U P.q-spinEnergy P.d P.U v ≤ P.d.δ^20) :
    let Cfill := 3*(M/4)*(BT+BT^(1/2:ℝ)+BT^(3/5:ℝ))
    let D := b*BT*2305+(1+2*I)+1
    P.F l ≤ replacementPsi (2*Cfill*b'/a') (P.F (4*l))+
      (2*Cfill*b'/a'+D/a')*P.u^(1/4:ℝ) := by
  have hu := H.u_pos
  have hm2 := (H.radius_candidate hm hm').1
  let Cfill := 3*(M/4)*(BT+BT^(1/2:ℝ)+BT^(3/5:ℝ))
  have hCf : 0 < Cfill := by dsimp [Cfill]; positivity
  let D := b*BT*2305+(1+2*I)+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hs := energy_saving P (by omega : 1 ≤ m) v hf.eq_out hgq hgv hqsave hrem hno'
  obtain ⟨htr₂, htrp, htrT⟩ := normalized_trace H hBT htail htrace
  obtain ⟨hlin, hpower⟩ := normalized_fill H hf hM hBT hm' htr₂ htrp
  have ht' : exteriorTail η P.q P.x m ≤
      BT*2305*P.u^(1/4:ℝ)*scale (Replace.lambda P.d) P.u :=
    (div_le_iff₀ (show 0 < scale (Replace.lambda P.d) P.u by
      linarith only [H.scale_ge_one])).mp htrT
  have hs' := normalize_saving H hm ha' (b := b') (D := D) (v := v) (by
    have hT := mul_le_mul_of_nonneg_left ht' hb.le
    have hd := tolerance H
    dsimp [D]
    nlinarith only [hs, hT, hd])
  exact combine ha' hb' hCf hD.le (Real.rpow_nonneg H.u_pos.le (1/4:ℝ))
    (annular_F_nonneg P H.localData l)
    (sub_nonneg.mp H.annulus_nonneg) hs' hlin hpower

end ReplacementAnnular

open ReplacementAnnular in
theorem CompactReplacementAnnular.proof_of
    (increment : CompactEnergyIncrement.Stmt) : CompactReplacementAnnular.Stmt := by
  intro M hM hfill c C rate hc hC hrate
  obtain ⟨a, b, η, ha, hb, hη, hquad⟩ :=
    CompactReplaceQuadraticSaving.proof c C rate hc hC hrate
  obtain ⟨BT, η', hBT, hη', hboundary⟩ := CompactReplaceBoundary.proof η hη
  obtain ⟨a', ba, ha', hba, hgrowthq⟩ := CompactReplaceGrowth.proof (2*a) (by positivity)
  obtain ⟨ab, b', hab, hb', hgrowthv⟩ := CompactReplaceGrowth.proof (2*b) (by positivity)
  let Cfill := 3*(M/4)*(BT+BT^(1/2:ℝ)+BT^(3/5:ℝ))
  have hCf : 0 < Cfill := by dsimp [Cfill]; positivity
  refine ⟨2*Cfill*b'/a', by positivity, ?_⟩
  intro CL cr agr hCL hcr hagr
  obtain ⟨Binc, ηi, τ₀, hBinc, hηi, hτ₀, hτ₀1, hinc⟩ :=
    increment 3 (by norm_num) CL cr C rate agr hCL hcr hC hrate hagr
  obtain ⟨Binc', hBinc', hinc'⟩ := hinc M (by linarith)
  refine ⟨τ₀, hτ₀, hτ₀1, ?_⟩
  intro ζ τ hζ hζ1 hτ hτle
  obtain ⟨t₁, ht₁, ht₁'⟩ := exp_tail_threshold η' hη'
  obtain ⟨t₂, ht₂, ht₂'⟩ := exp_tail_threshold (ηi/2) (by positivity)
  let u₀ := min 1 (min (τ/(16*M)) (min t₁ t₂))
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  let D := b*BT*2305+(1+2*Binc')+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2*Cfill*b'/a'+D/a', u₀, by positivity, hu₀, min_le_left _ _, ?_⟩
  intro A hA N
  obtain ⟨δ₀, hδ₀, hpoly⟩ := log_poly_small A hA N (show 0 < ζ/(125*Binc) by positivity)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro R inst P hK hreg hlocal hz ht hu hδ hs₀ hno l hl hl'
  have H : AnnularData P l := ⟨hlocal, hu.trans (min_le_left _ _), hl, hl'⟩
  obtain ⟨m, hm, hm', htrace⟩ := hboundary R P hlocal H.u_le_one l hl hl'
  obtain ⟨hm2, hside⟩ := H.radius_candidate hm hm'
  obtain ⟨v, hf⟩ := Filled.exists_filled H hM hfill hm hm'
  have hsmall : M*P.u < P.d.τ/8 := by
    have hu' := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (show 0 < 16*M by positivity)] at hu'
    rw [ht]
    nlinarith only [hu', hτ, hM]
  have hvchart := hf.chart H (by omega) hsmall
  have hno' : spinEnergy P.d P.U P.q-spinEnergy P.d P.U v ≤ P.d.δ^20 := by
    by_contra! h
    apply hno
    exact ⟨v, hf.eq_off (H.radius_support hm'), hvchart, by linarith only [h],
      hf.touching_bound H hM (by omega)⟩
  have htail := ht₁' P.u l H.u_pos
    (hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hl
  have htaii := ht₂' P.u l H.u_pos
    (hu.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hl
  have hi := hinc' τ hτ hτle P.s₀ R P.U P.K
    (ht ▸ hreg.1) hreg.2.1 hK.2.2.2 (ht ▸ hreg.2.2)
    (radius l) (by have := H.floor_ge; omega) H.side P.x P.q v
    (ht ▸ hlocal.2.1) (ht ▸ hvchart) (fun y hy => (hf.eq_off hm' y hy).symm)
  have hrem := increment_bound H (v := v) hBinc hBinc' hηi hζ hz htaii
    (hpoly P.d.δ P.s₀ (delta_pos hlocal.1) hδ (Nat.cast_nonneg _) hs₀)
    ⟨(le_add_of_nonneg_left (abs_nonneg _)).trans hi.1, fun hn =>
      hi.2 hn P.u H.u_pos.le (fun e he he' => by
        have hh := annular_insideBonds_mono (ball_mono_radius P.x H.radius_large)
          (insideBonds_mem.mpr ⟨he, he'⟩)
        exact ⟨(H.small_on_large e hh).trans (by nlinarith only [H.u_pos, hM]),
          hf.chord_bound H hM (by omega) e hh⟩)⟩
  have hqs := hquad R P.K hK P.x m hm2 hside P.q v hf.eq_out
  exact local_conclusion H hf hm hm' hM ha' hb hb' hBT hBinc' htrace htail hqs
    (fun z => ((hgrowthq P.d hlocal.1).2.1 z).1)
    (fun z => ((hgrowthv P.d hlocal.1).2.1 z).2) hrem hno'

end SigmaModel
