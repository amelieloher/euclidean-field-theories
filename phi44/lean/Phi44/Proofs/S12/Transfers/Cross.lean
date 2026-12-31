module

public import Phi44.Proofs.S12.Transfers.VectorEnergy
public import Phi44.Proofs.S12.Transfers.ScoreDerivative

/-!
# The cross term of the centered conditional square

Tweedie's differentiated identity converts the mean link paired
against the block sum into the quadratic form at paper lines 4056–4061.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44.Proofs.Transfers

private theorem row_pairing {I K : Type*} [Fintype I] [Fintype K]
    (B : Matrix K I ℝ) (u : I → ℂ) (v : K → ℂ) :
    pairing u (act Bᵀ v) = ∑ y, v y * pairing u (fun i => (B y i : ℂ)) := by
  simp only [pairing, act, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Real scaling of the first vector also scales the complex pairing. -/
public theorem pairing_real_scale {I : Type*} [Fintype I] (r : ℝ) (v w : I → ℂ) :
    pairing (fun i => (r : ℂ) * v i) w = (r : ℂ) * pairing v w := by
  simp only [pairing, map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]

private theorem row_pairing_re {K : Type*} [Fintype K]
    (C : Matrix K K ℝ) (v : K → ℂ) :
    (∑ y, v y * pairing v (fun j => (C y j : ℂ))).re = quadratic C v := by
  have he : (∑ y, v y * pairing v (fun j => (C y j : ℂ))) = conj (pairing v (act C v)) := by
    simp only [pairing, act, Finset.mul_sum, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, Complex.conj_re, quadratic]

private theorem quadratic_id_sub {K : Type*} [Fintype K] [DecidableEq K]
    (C : Matrix K K ℝ) (v : K → ℂ) :
    quadratic (1 - C) v = energy v - quadratic C v := by
  have hA (i : K) : act (1 - C) v i = v i - act C v i := by
    simp only [act, Matrix.sub_apply, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp [Matrix.one_apply, apply_ite]
  simp only [quadratic, pairing, hA, mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
  congr 1
  simp only [energy, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum, Complex.ofReal_re, Complex.sq_norm]

variable (Ch : ObservationChain) (J : Ch.LinkFamily)
variable
  (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
  (hp : ∀ i (hi : i ≤ Ch.M) z, IsProbabilityMeasure (Ch.stepLaw i hi z))
  (hJ : ∀ i ≤ Ch.M, ∀ u v,
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))

include hK hp hJ in
/-- The diagonal pairing of the scaled derivative of the conditional center
with the normalized block sum, using the row identity from (e.chain). -/
public theorem cross_from_rows (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (φ : TorusField (Ch.extSide (e + (d + 1))))
    (v : TorusSite (Ch.extSide (e + (d + 1))) → ℂ)
    {r : ℝ} (hr : 0 < r)
    (B : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide e)) ℝ)
    (C : Matrix (TorusSite (Ch.extSide (e + (d + 1)))) (TorusSite (Ch.extSide (e + (d + 1)))) ℝ)
    (hGram : gramC Ch J e (d + 1) h (fun j => (r : ℂ) * v j) φ < ∞)
    (hI : ∀ (b : TorusSite (Ch.extSide e) → ℂ) n (hn : e + (n + 1) ≤ Ch.M + 1) z j,
      Integrable (fun ψ => ∑ i, (J (e + n) z ψ i j : ℂ) *
        Ch.linkUp J e n (by omega) (fun _ (_ : Unit) => b) ψ () i)
        (Ch.stepLaw (e + n) (by omega) z))
    (hRows : ∀ i j, Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) k => (r * B i k : ℝ)) φ () j =
      ((1 - C) i j : ℝ)) :
    (pairing (fun j => (r : ℂ) * v j)
      (Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) => act Bᵀ v) φ ())).re = energy v - quadratic C v := by
  let p : FieldVector Ch (e + (d + 1)) := (φ, fun j => (r : ℂ) * v j)
  let μ := vectorPath Ch J hK hp e (d + 1) h p
  let : IsMarkovKernel (vectorPath Ch J hK hp e (d + 1) h) :=
    vectorPath_markov Ch J hK hp hJ e (d + 1) h
  let : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (vectorPath Ch J hK hp e (d + 1) h p))
  have hq (i : TorusSite (Ch.extSide e)) : MemLp (fun q : FieldVector Ch e => q.2 i) 2 μ := by
    refine memLp_of_vectorSq (fun i => ((measurable_pi_apply i).comp measurable_snd).aestronglyMeasurable) ?_ i
    change (∫⁻ q, vectorSq q.2 ∂vectorPath Ch J hK hp e (d + 1) h p) < ∞
    rw [vectorPath_gram Ch J hK hp hJ]
    exact hGram
  have hPair (b : TorusSite (Ch.extSide e) → ℂ) :
      Integrable (fun q : FieldVector Ch e => pairing q.2 b) μ :=
    pairing_integrable hq fun _ => memLp_const _
  have hInt (b : TorusSite (Ch.extSide e) → ℂ) :
      (∫ q, pairing q.2 b ∂μ) =
        pairing p.2 (Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) => b) φ ()) :=
    vectorPath_pairing Ch J hK hp hJ e (fun _ => b) (fun _ => measurable_const) (hI b) (d + 1) h p (hPair b)
  have he (y : TorusSite (Ch.extSide (e + (d + 1)))) :
      (∫ q, pairing q.2 (fun i => (B y i : ℂ)) ∂μ) = pairing v (fun j => ((1 - C) y j : ℝ)) := by
    have hh := hInt (fun i => ((r * B y i : ℝ) : ℂ))
    have hrx : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    apply mul_left_cancel₀ hrx
    calc
      _ = ∫ q, pairing q.2 (fun i => ((r * B y i : ℝ) : ℂ)) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun q => by
          simp only [pairing, Complex.ofReal_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [hh]
        have hR : Ch.linkUp J e (d + 1) h (fun _ (_ : Unit) k => ((r * B y k : ℝ) : ℂ)) φ () =
            fun j => (((1 - C) y j : ℝ) : ℂ) := funext (hRows y)
        rw [hR]
        exact pairing_real_scale r v _
  have hf : (∫ q, pairing q.2 (act Bᵀ v) ∂μ) = ∑ y, v y * pairing v (fun j => ((1 - C) y j : ℝ)) := by
    simp_rw [row_pairing]
    rw [integral_finsetSum _ (fun y _ => (hPair (fun i => (B y i : ℂ))).const_mul (v y))]
    exact Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).trans (congrArg (v y * ·) (he y))
  have hRe := congrArg Complex.re ((hInt (act Bᵀ v)).symm.trans hf)
  exact hRe.trans ((row_pairing_re (1 - C) v).trans (quadratic_id_sub C v))

end Phi44.Proofs.Transfers
