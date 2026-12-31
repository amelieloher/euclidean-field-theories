module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Stiff.JetStep.Folding
import SigmaModel.Proofs.Drift.MapFolding.TimeMapUniform
import SigmaModel.Proofs.Drift.MapFolding.PeriodOrder
import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
import SigmaModel.Proofs.Drift.MapFolding.Coupling
import SigmaModel.Proofs.Drift.MapFolding.FoldingInput
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment

/-!
# The period estimate at any large block side

Part of `ReferenceJetStep` (P2:L3006–3007): the finite map of the reference
tensors is the folded next tensor up to `C (t^(4-m/2) + t e^{-cs})`
(Paper 1 L2424–L2440). This is `SigmaModel.DriftMapPeriod.proof` of
`Drift/MapFolding/Period.lean` without the hypothesis that the side is dyadic.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace SigmaModel.ReferenceJetStep

open DriftMapFold

/-- The period estimate of Paper 1 without dyadicity of the block side. -/
theorem period_estimate (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ B : ℝ, 0 < B → ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧
    ∀ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
      (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
      (∀ i, IsForm F (κ i) ∧ driftSeriesNorm h (T i) ⟨0, 0, 0⟩ ≤ ENNReal.ofReal B ∧
        |α i| + |ζ i| ≤ B ∧ IsDriftJetLocal h (T i)) →
      IsDriftMapTrajectory φ L κ a T M α ζ →
      ∀ i (s : ℕ) [NeZero s], 3 ≤ s → ∀ m, m = 2 ∨ m = 4 ∨ m = 6 →
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        let P := Periods.square s s
        let r := driftCoupling (α i) (ζ i) t
        1 / 2 ≤ r ∧ driftTensorNorm P.dist c (fun I w =>
          driftSquareMap φ L s ((T i).eval t) t m I w -
            r * (((T (i + 1)).eval (t / r)).fold P).entry m I w) ≤
          ENNReal.ofReal (C * (t ^ (4 - m / 2) + t * Real.exp (-c * s))) := by
  classical
  obtain ⟨b, hF₀, hb, hF₀p, hF₀F, hF⟩ := folding_tensor_limits_all φ hφ F d hd
  obtain ⟨cs, hS₀, hcs, hS₀p, hS₀F, hS⟩ := DriftMapRegularity.scalar_parameters φ hφ F
  let a := cs/4/18/2
  let c := min b (a/2)
  let h₀ := min hF₀ hS₀
  have ha : 0 < a := by positivity
  have hc : 0 < c := lt_min hb (by positivity)
  have hca : c < a := (min_le_right _ _).trans_lt (half_lt_self ha)
  have hcb : c ≤ b := min_le_left _ _
  refine ⟨c,h₀,hc,lt_min hF₀p hS₀p,(min_le_left _ _).trans_lt hF₀F,?_⟩
  intro h hh hh₀
  obtain ⟨εF,hεF,LF,hLF⟩ := hF h hh (hh₀.trans (min_le_left _ _))
  obtain ⟨εS,A,hεS,hA,LS,hLS⟩ := hS h hh (hh₀.trans (min_le_right _ _))
  let ε := min εF εS
  have hε : 0 < ε := lt_min hεF hεS
  obtain ⟨N,hN⟩ := exists_nat_gt (6*cs/h)
  refine ⟨max LF (max LS N), ?_⟩
  intro L _ hL B hB
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  obtain ⟨Ag,hg,hscalar⟩ := hLS L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  obtain ⟨H,hH,hfold⟩ := hLF L ((le_max_left _ _).trans hL) (2*B) (by positivity)
  have hNL : (N : ℝ) ≤ L := by
    exact_mod_cast ((le_max_right LS N).trans ((le_max_right _ _).trans hL))
  have hscale : 6*cs < h*(L : ℝ) := by
    have h' := (div_lt_iff₀ hh).mp (hN.trans_le hNL)
    nlinarith
  have hscale₁ : cs/(4*L) < h/4 := by
    apply (div_lt_iff₀ (show 0 < 4*(L : ℝ) by positivity)).mpr
    have h' := hcs
    nlinarith
  have hscale₂ : cs/4*6 ≤ h/4 * (L : ℝ) := by nlinarith
  obtain ⟨J₂,hJ₂,he₂⟩ := finite_time_map_uniform (d := d) hg (q := 1) (Or.inl rfl)
    hh hcs hA.le hB.le hscale₁ hscale₂ hscalar
  obtain ⟨J₄,hJ₄,he₄⟩ := finite_time_map_uniform (d := d) hg (q := 3) (Or.inr (Or.inl rfl))
    hh hcs hA.le hB.le hscale₁ hscale₂ hscalar
  obtain ⟨J₆,hJ₆,he₆⟩ := finite_time_map_uniform (d := d) hg (q := 5) (Or.inr (Or.inr rfl))
    hh hcs hA.le hB.le hscale₁ hscale₂ hscalar
  let δ := min 1 (ε/(2*B))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨τ,hτ,hτ₁,hcoupling⟩ := coupling_lower_bound hB
  let t₀ := min τ (δ/2)
  have ht₀ : 0 < t₀ := lt_min hτ (half_pos hδ)
  obtain ⟨C₂,hC₂,horder₂⟩ := period_order_bound (d := d) (L := L) (φ := φ)
    (q := 1) (Or.inl rfl) hc.le hca hcb hH hJ₂ hB.le hδ
  obtain ⟨C₄,hC₄,horder₄⟩ := period_order_bound (d := d) (L := L) (φ := φ)
    (q := 3) (Or.inr (Or.inl rfl)) hc.le hca hcb hH hJ₄ hB.le hδ
  obtain ⟨C₆,hC₆,horder₆⟩ := period_order_bound (d := d) (L := L) (φ := φ)
    (q := 5) (Or.inr (Or.inr rfl)) hc.le hca hcb hH hJ₆ hB.le hδ
  refine ⟨C₂+C₄+C₆,t₀,by positivity,ht₀,?_⟩
  intro κ Acoef T M α ζ hbounded htraj i s _ _hs m hm t ht htt₀ P r
  obtain ⟨hform,hNT,hαζ,hT⟩ := hbounded i
  obtain ⟨_,hK,_,_,_,hMgerm,hmatch,_,_⟩ := htraj i
  have hM : ∀ᶠ u in 𝓝 (0 : ℝ), IsDriftPlaneMap φ L ((T i).eval u) u (M i u) := by
    obtain ⟨η,hη,he⟩ := hMgerm
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-η) η from
      ⟨by linarith,hη⟩)] with u hu
    exact he u (abs_lt.mpr hu)
  have htτ : t ≤ τ := htt₀.trans (min_le_left _ _)
  have htδ : t < δ := (htt₀.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hr := hcoupling (α i) (ζ i) t hαζ ht.le htτ
  refine ⟨hr,?_⟩
  have hsmall (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      |u| ≤ 1 ∧ 2*B*|u| ≤ ε := by
    have hu' := abs_lt.mpr hu
    refine ⟨(hu'.trans_le (min_le_left _ _)).le, ?_⟩
    have h' := (le_div_iff₀ (show 0 < 2*B by positivity)).mp
      ((hu'.trans_le (min_le_right _ _)).le)
    linarith
  have hloc (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∃ k, ((T i).eval u).K = convKer k ∧ IsDriftScalar F h ε k :=
    eval_scalar_neighbourhood_signed (T i) hh.le hB.le hform hK hT hNT
      (hsmall u hu).1 (hsmall u hu).2
  have hlocS (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∀ᶠ v in 𝓝 u, ∃ k, ((T i).eval v).K = convKer k ∧ IsDriftScalar F h εS k := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    obtain ⟨k,hk,hκ⟩ := hloc v hv
    exact ⟨k,hk,scalar_radius_mono (min_le_right _ _) hκ⟩
  have hlimit (q : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5) (u : ℝ) (hu : u ∈ Ioo (-δ) δ) :
      ∃ U, TensorFoldEstimate b (H*|u|)
        (fun s _ => driftSquareMap φ L s ((T i).eval u) u (q+1)) U := by
    obtain ⟨k,hk,hκ⟩ := hloc u hu
    obtain ⟨hFt,hGt,hFN,hGN⟩ := eval_local_tensor_bounds_signed (T i) hB.le
      (hsmall u hu).1 hT hNT
    have he : (fun x y : Lattice => euclNorm (x-y)) = fun x y => euclNorm (y-x) := by
      funext x y
      rw [← ObsTorus.euclNorm_neg, neg_sub]
    exact hfold k ((T i).eval u) u (hsmall u hu).1
      (scalar_radius_mono (min_le_left _ _) hκ) hk hFt hGt
      (by rwa [he]) (by rw [he]; exact hGN.trans (ENNReal.ofReal_le_ofReal (by linarith))) q hq
  have h₂ := horder₂ (T i) (T (i+1)) (M i) (α i) (ζ i) hαζ hmatch hM
    (hlimit 1 (Or.inl rfl))
    (fun s _ I w hw u hu => he₂ (T i) hT hNT u (hsmall u hu).1 (hlocS u hu) s I w hw)
    t ht htδ (htτ.trans hτ₁) hr s
  have h₄ := horder₄ (T i) (T (i+1)) (M i) (α i) (ζ i) hαζ hmatch hM
    (hlimit 3 (Or.inr (Or.inl rfl)))
    (fun s _ I w hw u hu => he₄ (T i) hT hNT u (hsmall u hu).1 (hlocS u hu) s I w hw)
    t ht htδ (htτ.trans hτ₁) hr s
  have h₆ := horder₆ (T i) (T (i+1)) (M i) (α i) (ζ i) hαζ hmatch hM
    (hlimit 5 (Or.inr (Or.inr rfl)))
    (fun s _ I w hw u hu => he₆ (T i) hT hNT u (hsmall u hu).1 (hlocS u hu) s I w hw)
    t ht htδ (htτ.trans hτ₁) hr s
  rcases hm with rfl | rfl | rfl
  · exact h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))
  · exact h₄.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))
  · exact h₆.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)))

end SigmaModel.ReferenceJetStep
