module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.Legendre.Lower
public import YMFlow.M1.Proofs.Legendre.Integ2

public section

namespace YMFlow.M1.Legendre

open MeasureTheory Matrix YMFlow

theorem fourierPair_eq {η : ℝ} {K : Kern} (S : Setup η K) (L : Facts.LaplacianStmt)
    {f : Field ℤ ℝ} (hf : IsTestField f) :
    fourierPair K.transInv f f = ∫ k, qf K f k ∂fourierMeasure := by
  rw [integral_fm]
  unfold fourierPair qf
  have h := integral_re (integrable_form S L hf)
  simp only [RCLike.re_to_complex] at h
  rw [h]

theorem proof : (_root_.YMFlow.Facts.Fourier.Stmt ∧ _root_.YMFlow.Facts.Fourier.L1Stmt ∧
    _root_.YMFlow.Facts.LaplacianStmt) → _root_.YMFlow.Legendre.Stmt := by
  rintro ⟨⟨FT, -, -, h3, -, h5, h6⟩, -, L⟩ η hη K ⟨hS, hT, hK, hG, hC⟩
  have S : Setup η K := ⟨hη, hS, hT, hK, hG, hC⟩
  refine ⟨fun k hk hk0 => S.pointwise (hvec_ne_of_hsq_pos (L.2.2.2 k hk hk0).1), S.neg,
    fun i i' => integrable_entry S L i i', fun f hf => ⟨integrable_form S L hf, ?_⟩⟩
  have hV : Integrable (qf K f) fourierMeasure :=
    (integrable_fm_iff _).2 ((integrable_form S L hf).re)
  rw [fourierPair_eq S L hf]
  exact lub_main (FT := FT) (h6 Dir) (fun a ha => (h5 a ha).2.2) (fun a x => (h3 a x).2) S L hf hV

end YMFlow.M1.Legendre
