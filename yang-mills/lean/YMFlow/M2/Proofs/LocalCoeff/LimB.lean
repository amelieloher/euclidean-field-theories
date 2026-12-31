module

public import YMFlow.M2.Proofs.LocalCoeff.Lim
public import YMFlow.M2.Proofs.LocalCoeff.JetLim
public import YMFlow.Lib.Poly.PJ1
public import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3
import YMFlow.Lib.Poly.PJ4

/-!
# l.localcoeff: (iii), the limit `m → ∞` (Step 2, 12:310-316)

For fixed `i`, `P_{i,j}` converges as `m → ∞` in some `‖·‖°_ν` (`lim_ploc`, induction on `i`): if `G_m → L`,
then `⟨(G_m∘𝒲)_k⟩^{(m+i)}_{j''} → g` (l.treepoly (i) bounds `(G_m - L)∘𝒲`, x.formalz `PartBound` and
`PartLin` bound its average, `PartLim` gives the limit of the average of `(L∘𝒲)_k`; `term_cvg`), and the
coefficients `τ_i` converge (`tau_tendsto`; `term_cvg'`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset Filter M2
open scoped ENNReal Topology

variable {N : ℕ} {ε : ℝ} (K : Construction N ε) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n)

theorem cvg_compW (hT : Lib.Poly.TPF N) {G : ℕ → ZPoly N} {L : ZPoly N} {D : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hG : ∀ m, Lib.Poly.Good (G m) D) (hLg : Lib.Poly.Good L D) (hc : Cvg ν G L) (k : ℕ) :
    Cvg (ν / 2) (fun m => compWPoly (G m) k) (compWPoly L k) := by
  obtain ⟨CT, -, hTk⟩ := hT ν hν D k
  have h2 := ENNReal.Tendsto.const_mul hc (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal CT)
  rw [mul_zero] at h2
  refine tendsto_zero_of_le h2 ?_
  filter_upwards [hc.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))] with m hm
  have hGL := (hG m).sub hLg
  rw [← Lib.Poly.compWPoly_sub hT (hG m) hLg]
  exact (hTk _ hGL.1 hGL.2.1 hm.ne).2.2.2.1

theorem term_cvg (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hLim : FormalZ.PartLim K) {G : ℕ → ZPoly N} {L : ZPoly N} {D : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hG : ∀ m, Lib.Poly.Good (G m) D) (hLg : Lib.Poly.Good L D) (hLn : ZPoly.wnorm ν L ≠ ⊤) (hc : Cvg ν G L) (i k j : ℕ) :
    ∃ (ν' : ℝ) (D' : ℕ) (g : ZPoly N), 0 < ν' ∧ Lib.Poly.Good g D' ∧ ZPoly.wnorm ν' g ≠ ⊤ ∧
      Cvg ν' (fun m => avgLevel K H n Fd.W (m + i) (compWPoly (G m) k) j) g := by
  obtain ⟨CT, -, hTk⟩ := hT ν hν D k
  have tL := hTk L hLg.1 hLg.2.1 hLn
  have hcLn : ZPoly.wnorm (ν / 2) (compWPoly L k) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLn) tL.2.2.2.1
  obtain ⟨ν₁, C₁, hν₁, hb⟩ := hB n Fd (D + k) j (ν / 2) (half_pos hν)
  obtain ⟨ν₂, hν₂, hl⟩ := hLim n Fd (D + k) j (ν / 2) (half_pos hν)
  obtain ⟨g, hg⟩ := hl H (compWPoly L k) tL.2.1 hcLn
  set ν₃ := min ν₁ ν₂
  have hRn : ∀ m, ZPoly.wnorm ν₃ (avgLevel K H n Fd.W (m + i) (compWPoly L k) j) ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcLn)
      ((Lib.Poly.wnorm_mono (min_le_left _ _) _).trans (hb H (m + i) _ tL.2.1))
  have hAl := fun m => hA Fd.c Fd.Cj n Fd.W H (m + i) (compWPoly L k) (D + k) j
  have hg' : Cvg ν₃ (fun m => avgLevel K H n Fd.W (m + i) (compWPoly L k) j) g :=
    Cvg.mono (hg.comp (tendsto_add_atTop_nat i)) (min_le_right _ _)
  obtain ⟨g', hg'g, hg'n, hg'c⟩ := limit_good (lt_min hν₁ hν₂) (fun m => (hAl m).1 tL.2.1)
    (fun m => (hAl m).2.2.2) hRn hg'
  have gcL := Lib.Poly.good_compWPoly hT hLg k
  refine ⟨ν₃, D + k + j, g', lt_min hν₁ hν₂, hg'g, hg'n,
    Cvg.of_bound (C := C₁) (fun m f => avgLevel K H n Fd.W (m + i) f j) (cvg_compW hT hν hG hLg hc k)
      (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_) hg'c⟩
  · have := Lib.Poly.avg_add K H Fd hL ((Lib.Poly.good_compWPoly hT (hG m) k).sub gcL) gcL (m + i) j
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  · exact (Lib.Poly.wnorm_mono (min_le_left _ _) _).trans (hb H (m + i) _
      ((Lib.Poly.good_compWPoly hT (hG m) k).sub gcL).1)

theorem term_cvg' (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hLim : FormalZ.PartLim K) {G : ℕ → ZPoly N} {L : ZPoly N} {D : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hG : ∀ m, Lib.Poly.Good (G m) D) (hLg : Lib.Poly.Good L D) (hLn : ZPoly.wnorm ν L ≠ ⊤) (hc : Cvg ν G L)
    (i J k j : ℕ) : CvgEx (fun m => Lib.Poly.dsc (fun d => Lib.Poly.tau Fd.a m n i J (k + j) d)
      (avgLevel K H n Fd.W (m + i) (compWPoly (G m) k) j)) := by
  obtain ⟨ν', D', g, hν', hg, hgn, hgc⟩ := term_cvg K H Fd hT hB hA hL hLim hν hG hLg hLn hc i k j
  set Dm := max (D + k + j) D'
  have hRD : ∀ m, (avgLevel K H n Fd.W (m + i) (compWPoly (G m) k) j).DegLE Dm := fun m =>
    ((Lib.Poly.good_avg K H Fd hB hA (Lib.Poly.good_compWPoly hT (hG m) k) (m + i) j).mono (le_max_left _ _)).1
  obtain ⟨Aa, hAa⟩ := Lib.Poly.a_bound Fd
  obtain ⟨Cτ, M, -, hτ⟩ := Lib.Poly.tau_bound hAa J (k + j) Dm
  refine ⟨ν', Dm, Lib.Poly.dsc (fun d => Lib.Poly.tau (aInf Fd.ainf) 0 n i J (k + j) d) g, hν',
    (hg.mono (le_max_right _ _)).dsc _, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn)
      (Lib.Poly.wnorm_dsc_le hg.1 (B := ∑ d ∈ range (D' + 1), |Lib.Poly.tau (aInf Fd.ainf) 0 n i J (k + j) d|)
        (fun d hd => single_le_sum (f := fun d => |Lib.Poly.tau (aInf Fd.ainf) 0 n i J (k + j) d|)
          (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))) ν'),
    Cvg.scale hgc hRD (hg.mono (le_max_right _ _)).1 hgn (fun d _ => tau_tendsto (a_tendsto Fd) i J (k + j) d)
      (fun m d hd => hτ J le_rfl (k + j) le_rfl d hd m i)⟩

theorem lim_ploc (hT : Lib.Poly.TPF N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) (hL : FormalZ.PartLin K)
    (hLim : FormalZ.PartLim K) (F : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hDep : DependsOn F (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X) :
    ∀ i j : ℕ, CvgEx (fun m => Ploc K H n Fd.W Fd.a m F i j) := by
  intro i
  induction i with
  | zero => exact fun j => ⟨1, j, Lib.Poly.P0 F j, one_pos, Lib.Poly.P0_good F X hDep hCk j,
      Lib.Poly.P0_wnorm_ne_top F X hDep hCk j 1, Cvg.const 1 _⟩
  | succ i ih =>
    intro j
    have e : (fun m => Ploc K H n Fd.W Fd.a m F (i + 1) j) = fun m =>
        ∑ j' ∈ range (j + 1), ∑ k ∈ range (n + 1), ∑ j'' ∈ range (n + 1 - k),
          Lib.Poly.dsc (fun d => Lib.Poly.tau Fd.a m n i (j - j') (k + j'') d)
            (avgLevel K H n Fd.W (m + i) (compWPoly (Ploc K H n Fd.W Fd.a m F i j') k) j'') := by
      funext m
      rw [Lib.Poly.Ploc_succ_sum]
      exact sum_congr rfl fun j' _ => Lib.Poly.stepCoeff_eq K H n Fd.W Fd.a m i (j - j') _
    rw [e]
    refine CvgEx.sum _ fun j' _ => CvgEx.sum _ fun k _ => CvgEx.sum _ fun j'' _ => ?_
    obtain ⟨ν, D, L, hν, hLg, hLn, hc⟩ := ih j'
    exact term_cvg' K H Fd hT hB hA hL hLim (D := D + j') hν
      (fun m => (Lib.Poly.Ploc_good K H Fd F hT hB hA X hDep hCk m i j').1.mono (by omega))
      (hLg.mono (by omega)) hLn hc i (j - j') k j''

end YMFlow.M2.Proofs.LocalCoeff
