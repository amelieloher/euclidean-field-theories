module

public import SigmaModel.Proofs.Grad.SourceBound.AtField
public import SigmaModel.Proofs.Grad.SourceBound.TaylorReadout

/-!
# GradSourceBound
P2:L3146–3167 and P2:L3166–3192. The short-gauge term and the rotating
coordinates give a quadratic remainder in the local scale. The derivative
of the compressed quadratic gives the linear kernel.
-/

public section

namespace SigmaModel

open Compact Grad Stiff MeasureTheory Finset GradSourceBound
open scoped NNReal ENNReal

theorem GradSourceBound.proof_of (taylor : GradLocalTaylor.Stmt) : GradSourceBound.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  obtain ⟨αT, cT, C₀, τT, hαT, hcT, hC₀, hτT, htaylor⟩ :=
    taylor d L hd hL trunc M M' p a B γ csp ha hB hγ hcsp
  let η := min αT (min a cT / 8)
  have hη : 0 < η := lt_min hαT (div_pos (lt_min ha hcT) (by norm_num))
  have hηT : η ≤ αT := min_le_left _ _
  have hηa : 8*η ≤ a := by
    have hh : η ≤ a/8 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    linarith only [hh]
  have hηc : 4*η ≤ cT := by
    have hh : η ≤ cT/8 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    linarith only [hh,hη]
  obtain ⟨S, hS, hmass⟩ := CompactLocalCentres.exp_siteDist_sum hη
  obtain ⟨A, hA, hedge⟩ := GradCoordinateMoments.exists_edgeAverage_le hη
  let S' := (L+1 : ℝ)^2*S
  let R := A+1
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hS' : 0 ≤ S' := mul_nonneg (sq_nonneg _) hS0
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨η, min τT (1/2), 4*η, hη, lt_min hτT (by norm_num), by positivity, ?_⟩
  intro α _ hαη r hr
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  obtain ⟨J, hJ, hT⟩ := htaylor η hη hηT (r+r)
    (hr.trans (le_add_of_nonneg_right (by positivity)))
  let C := C₀ * R^2 + J
  let K₀ := kernelCost η a B S
  let K₁ := remainderCost d η B S S' J C R
  let K₂ := K₁*R + K₀*C*S'
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀,kernelCost,frameCost]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁,remainderCost,frameCost]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  refine ⟨1+K₀+K₁+K₂, by positivity, fun τ hτ hτ₀ => ?_⟩
  obtain ⟨b₀, hb₀, hT⟩ := hT τ hτ (hτ₀.trans (min_le_left _ _))
  refine ⟨b₀, hb₀, fun g D hg hDt hDtr hb V hV E hI w hw => ?_⟩
  have hτ1 : τ ≤ 1/2 := hτ₀.trans (min_le_right _ _)
  have hb1 : 1 ≤ D.b := hb₀.trans hb
  have hbp : 0 ≤ D.b := zero_le_one.trans hb1
  have he (x : g.X) : edgeAverage η (Bg.ambientConfig V) (g.index x) ≤ A :=
    (hedge g.coarse (d+1) τ hτ.le V hV (g.index x)).trans
      (mul_le_of_le_one_right hA.le (by linarith only [hτ1]))
  have hR' (x : g.X) : localScale D η V x ≤ R := by
    have hh : D.b ^ (-(1/2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb1 (by norm_num)
    exact (add_le_add hh (he x)).trans_eq (add_comm _ _)
  obtain ⟨hμ, _, hm, hj⟩ := hT g D hg hDt hDtr hb V hV E hI
  let := hμ
  have ht : TaylorInput D V E r η cT J C₀ := by
    refine ⟨fun x => ⟨(hm x).1, (hm x).2⟩, fun j h₁ h₃ I x hx v hv => ?_⟩
    have hh := hj j h₁ h₃ I x hx v hv
    exact ⟨hh.2.2.1,hh.2.2.2⟩
  have ht' := ht.readout hbp hJ.le hC₀.le hη.le hηc
    (fun x => (he x).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨hleg, _, hφ, hreg, hP, _, _, _, hq, _, hE, hp, hW, _⟩ := hI
  have hbase : Base D V E :=
    ⟨hd, hDt ▸ hτ, by linarith only [hDt,hτ1], hφ, hE, fun x =>
      norm_ne_zero_iff.mp (by linarith only [hp x]), hq, hreg.1, hW.2.1.1⟩
  have hfield : FieldBounds D V E η a B γ S S' J C R r :=
    ⟨hbase,hleg,hP,hp,hreg.2.1,hbp,hR',hmass g.coarse,mass_fine hleg hg hmass,ht'⟩
  obtain ⟨hn,K,hK,hrem⟩ := at_field hfield hη hηa hB hS0 hS' hJ.le hC hr1 hw
  have htmono (x : g.X) :
      edgeAverage η (generator V w) (g.index x) ≤ edgeAverage α (generator V w) (g.index x) :=
    edge_antitone hαη _ _
  have hlmono (x : g.X) : localScale D η V x ≤ localScale D α V x :=
    add_le_add le_rfl (edge_antitone hαη _ _)
  have htη (x : g.X) : 0 ≤ edgeAverage η (generator V w) (g.index x) :=
    Grad.edgeAverage_nonneg ..
  have hlη (x : g.X) : 0 ≤ localScale D η V x := Grad.localScale_nonneg D hbp η V x
  have hlα (x : g.X) : 0 ≤ localScale D α V x := Grad.localScale_nonneg D hbp α V x
  refine ⟨fun x => ⟨(hn x).mem, (hn x).upper.trans ?_⟩, K, fun x y => (hK x y).trans ?_,
    fun x => ⟨(hrem x).mem, (hrem x).upper.trans ?_⟩⟩
  · exact mul_le_mul (mul_le_mul (by linarith only [hK₀,hK₁]) (hlmono x)
      (hlη x) (by positivity)) (htmono x) (htη x) (mul_nonneg (by positivity) (hlα x))
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hK₁,hK₂])
      (Real.exp_nonneg _)) (htmono x) (htη x) (by positivity)
  · exact mul_le_mul (mul_le_mul (by linarith only [hK₀,hK₂])
      (pow_le_pow_left₀ (hlη x) (hlmono x) 2) (sq_nonneg _) (by positivity)) (htmono x)
        (htη x) (by positivity)

end SigmaModel
