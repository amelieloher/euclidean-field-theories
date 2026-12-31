module

public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.CubeGauge.Path
public import YMFlow.M1.Proofs.CubeGauge.Tree
public import YMFlow.M1.Proofs.CubeGauge.Geo
public import YMFlow.M1.Proofs.CubeGauge.Ent
public import YMFlow.M1.Proofs.CubeGauge.Lip
public import YMFlow.M1.Proofs.CubeGauge.Flat
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Misc.Misc10

/-!
# Statement 5.11 (CubeGauge): the path-product gauge of a cube and the block average in it

The proof is in the helper modules `YMFlow.M1.Proofs.CubeGauge.*`: `Path` (path products and the strip of plaquettes),
`Tree` (the gauge transformation, continuity, part (i)), `Geo`, `Flat` (distances; the region near a coarse link),
`Ent` (`|V|` against the entries of `V - 1`), `Lip` (the derivative of `q_i` along a ray), `Dirac` (the point masses of
Axiom a.average(ii)). The main theorem puts them together.
-/

public section

namespace YMFlow.M1.CubeGauge

open YMFlow
open YMFlow.CubeGauge (InCornerCube)

variable {N : ℕ} {ε : ℝ}

/-- `q_i` at the flat field is `1`. -/
theorem q_one (K : Construction N ε) {Lc Lf : ℕ+} (h : (Lf : ℕ) = K.b * Lc) (F : Lib.Misc.SUAbs N)
    (e : Link (Torus Lc)) : K.q e.2 1 = 1 := by
  have h1 : ∀ p ∈ plaqNear (coarsePos h e) (K.R₀ * K.b), absSU (hol (1 : Field (Torus Lf) (SU N)) p) ≤ K.δ₀ := by
    intro p _
    have : hol (1 : Field (Torus Lf) (SU N)) p = 1 := by simp [hol]
    rw [this, F.one]; exact K.δ₀_pos.le
  have ω0 : Ω Lc := fun _ => 0
  have h2 := K.Q_flat h 1 ω0 e h1
  have h3 := K.Q_one h ω0
  have h4 : translate (coarseZ K.b (liftPt e.1)) (periodic Lf (1 : Field (Torus Lf) (SU N))) = 1 := rfl
  rw [h4] at h2
  rw [← h2, h3]; rfl

theorem entry_le_of_ent (W : SU N) (r : ℝ) (h : ‖ent W - ent (1 : SU N)‖ ≤ r) (s t : Fin N) :
    ‖(W : Matrix (Fin N) (Fin N) ℂ) s t - (1 : Matrix (Fin N) (Fin N) ℂ) s t‖ ≤ r := by
  have h1 : ‖(ent W - ent (1 : SU N)) s t‖ ≤ ‖(ent W - ent (1 : SU N)) s‖ := norm_le_pi_norm _ t
  have h2 : ‖(ent W - ent (1 : SU N)) s‖ ≤ ‖ent W - ent (1 : SU N)‖ := norm_le_pi_norm _ s
  have := h1.trans (h2.trans h)
  simpa [ent] using this

/-- The numerical constants of the statement. -/
theorem consts_le (a1 a2 a3 t δ₀ C : ℝ) (hδ₀ : 0 < δ₀) (ha1 : a1 = 1 / δ₀) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (ht : 0 ≤ t) (hC : C = a1 + a2 * (1 / δ₀) + a3) (hCt : C * t ≤ 1) :
    t ≤ δ₀ ∧ a2 * t ≤ δ₀ ∧ a3 * t ≤ C * t := by
  have hp1 : 0 ≤ 1 / δ₀ := by positivity
  have hp2 : 0 ≤ a2 * (1 / δ₀) := by positivity
  have h1 : (1 / δ₀) * t ≤ 1 := by nlinarith [mul_nonneg hp2 ht, mul_nonneg ha3 ht]
  have h2 : (a2 * (1 / δ₀)) * t ≤ 1 := by nlinarith [mul_nonneg hp1 ht, mul_nonneg ha3 ht]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h1 hδ₀.le
    have e : δ₀ * ((1 / δ₀) * t) = t := by field_simp
    linarith
  · have := mul_le_mul_of_nonneg_left h2 hδ₀.le
    have e : δ₀ * ((a2 * (1 / δ₀)) * t) = a2 * t := by field_simp
    linarith
  · nlinarith [mul_nonneg hp1 ht, mul_nonneg hp2 ht]

/-- **Statement 5.11** (CubeGauge, note:1250-1266). Uses Statement 2.8 (the inequalities of `|·|`, `|exp A| ≤ |A|`, the
logarithm); Statement 2.9 is not needed. -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Mixed.Stmt N) →
      _root_.YMFlow.CubeGauge.Stmt N ε K := by
  intro N ε K hSU _
  have hN2 := K.two_le_N
  obtain ⟨hmul, hconj, hinv, hexp, ⟨Clog, hClog, hlog⟩, -⟩ := hSU hN2
  have F : Lib.Misc.SUAbs N := ⟨hmul, hconj, hinv, Lib.SUChart.absSU_one (by omega)⟩
  have hCq : 0 ≤ K.Cq 1 := Cq_nonneg K F 0
  have hδ₀ := K.δ₀_pos
  set a3 : ℝ := Real.sqrt N * (3 * K.Cq 1 * Clog) with ha3
  have ha3n : 0 ≤ a3 := by positivity
  refine ⟨1 / K.δ₀ + 12 * Clog * (1 / K.δ₀) + a3, by positivity, ?_⟩
  intro Lc Lf h z d hd1 hd2
  refine ⟨gaugeT z d, continuous_gaugeT z d, ?_⟩
  intro δ U hδ hU
  have hlinks := cube_links F z d hd2 δ hδ U hU
  refine ⟨hlinks, ?_⟩
  intro hCd e hcube
  set Ũ := gaugeAct (gaugeT z d U) U with hŨ
  have hUt : ∀ p : Plaq (Torus Lf), PlaqWithin (InCornerCube z d) p → absSU (hol Ũ p) ≤ δ := by
    intro p hp
    rw [hŨ, Lib.Misc.hol_gaugeAct, hconj]; exact hU p hp
  have hdδ : (0 : ℝ) ≤ d * δ := by positivity
  obtain ⟨ht1, ht2, ht3⟩ := consts_le (1 / K.δ₀) (12 * Clog) a3 (d * δ) K.δ₀ _ hδ₀ rfl (by positivity)
    ha3n hdδ rfl (by nlinarith [hCd])
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hδδ₀ : δ ≤ K.δ₀ := le_trans (by nlinarith) ht1
  have hflatU := plaqNear_bound K h z d e hcube U δ hU
  have hflatŨ := plaqNear_bound K h z d e hcube Ũ δ hUt
  have hQU : ∀ ω, K.Q h U ω e = K.q e.2 (translate (coarseZ K.b (liftPt e.1)) (periodic Lf U)) :=
    fun ω => K.Q_flat h U ω e fun p hp => (hflatU p hp).trans hδδ₀
  have hQŨ : ∀ ω, K.Q h Ũ ω e = K.q e.2 (translate (coarseZ K.b (liftPt e.1)) (periodic Lf Ũ)) :=
    fun ω => K.Q_flat h Ũ ω e fun p hp => (hflatŨ p hp).trans hδδ₀
  have hindU : ∀ ω ω' : Ω Lc, K.Q h U ω e = K.Q h U ω' e := fun ω ω' => by rw [hQU, hQU]
  have hindŨ : ∀ ω ω' : Ω Lc, K.Q h Ũ ω e = K.Q h Ũ ω' e := fun ω ω' => by rw [hQŨ, hQŨ]
  refine ⟨hindU, hindŨ, fun ω => ⟨Lib.Misc.Q_gauge_pointwise K h _ U e hindU hindŨ ω, ?_⟩⟩
  rw [hQŨ ω]
  have hV := V_bound K h z d e hcube Ũ (3 * d * δ) hlinks
  have hρ : (0 : ℝ) ≤ 3 * d * δ := by positivity
  have hsmall : 4 * (Clog * (3 * d * δ)) ≤ K.δ₀ := by nlinarith
  have hc := q_close K F Clog hClog hCq hlog hexp e.2
    (translate (coarseZ K.b (liftPt e.1)) (periodic Lf Ũ)) _ hρ hV hsmall
  rw [q_one K h F e] at hc
  have hent := absSU_le_entries (by omega) (K.q e.2 (translate (coarseZ K.b (liftPt e.1)) (periodic Lf Ũ)))
    (K.Cq 1 * (Clog * (3 * d * δ))) (by positivity) (entry_le_of_ent _ _ hc)
  refine hent.trans ?_
  nlinarith

end YMFlow.M1.CubeGauge
