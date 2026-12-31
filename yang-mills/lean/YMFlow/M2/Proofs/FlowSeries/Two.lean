module

public import YMFlow.M2.Proofs.FlowSeries.Setup
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# Part (ii) of l.flowseries (helper)

l.graphs (i) with the constants of `setup`, and x.vertices (`PartNorm`, `PartDeg`) for the seeds, at the rate
`ν'' = min ν' (c/2)`; the same bounds for every level `m` and every limit (the actions of the limit have the
constants of the flow, `K_∞` is in the class).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- The seeds of one weight `j` are bounded in every degree. -/
theorem seeds_bound (hV : Vertices.Stmt N ε K) {r : ℝ} {j : ℕ} (hj : 1 ≤ j) (Cs : ℕ → ℝ)
    (hCs : ∀ d, ∀ (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l),
      M2.kernANorm (posZ K.b) r (seedZ K H q G j d) ≤
        ENNReal.ofReal (Cs d) + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r)
    {B : ℝ} (hB0 : 0 ≤ B) (H : HaarChart N) (G : ℕ → (l : ℕ) → Form N l)
    (hG : ∀ h l, l ≤ j + 2 → (G h l).wnorm r ≤ ENNReal.ofReal B) (d : ℕ) :
    M2.kernANorm (posZ K.b) r (seedZ K H q G j d) ≤
      ENNReal.ofReal (∑ d ∈ Finset.range (j + 3), (|Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B)) := by
  by_cases hd : d ≤ j + 2
  · refine (hCs d H q G).trans ?_
    have h1 : ENNReal.ofReal (Cs d) + (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r ≤
        ENNReal.ofReal (|Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B) := by
      rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _))
        (by gcongr; exact hG _ d hd)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Finset.single_le_sum (f := fun d => |Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B)
      (fun d _ => by positivity) (Finset.mem_range.2 (by omega))
  · have h0 : seedZ K H q G j d = 0 := (hV.1 H q G).1 j hj d (Or.inl (by omega))
    rw [h0, Lib.Resolvent.kernANorm_zero]
    exact zero_le

/-- **Part (ii).** -/
theorem partII (hKm : KmAll.Stmt N ε K) (hG : GraphsBound.Stmt N ε K) (hV : Vertices.Stmt N ε K)
    (hD : DerivNorm.Stmt N) (Fd : PertFlow K q) : M2.FlowSeries.PartII K Fd := by
  intro j hj
  obtain ⟨η, ν, _Ckm, hη, hη1, hν, -, -, hm, hinf, hGI⟩ := setup hKm hD Fd j one_pos
  obtain ⟨ν', Cg, hν', hbd, -⟩ := hG.2 j η ν hη hη1 hν
  have hc := Lib.Misc.flow_c_pos Fd
  obtain ⟨B, hB0, hB⟩ := Lib.OneStep.forms_bound (q := q) (Cj := Fd.Cj) hD hc j
  set ν'' := min ν' (Fd.c / 2)
  choose Cs hCs using fun d => hV.2.2.1 ν'' j d hj
  set Cv := ∑ d ∈ Finset.range (j + 3), (|Cs d| + (Fintype.card (LieIdx N) : ℝ) ^ d * B)
  have hCv : 0 ≤ Cv := Finset.sum_nonneg fun d _ => by positivity
  have hfB : ∀ (W : Fin (q + 1) → LocalAction N Fd.c Fd.Cj) h l, l ≤ j + 2 →
      (actionForms W h l).wnorm ν'' ≤ ENNReal.ofReal B := fun W h l hl =>
    (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)).trans (hB W h l hl)
  have bundle : ∀ (H : HaarChart N) (Kq : Kern) (W : Fin (q + 1) → LocalAction N Fd.c Fd.Cj),
      InClass η ν Kq →
      HeatConvZ K H q Kq (actionForms W) j ∧
      (∀ d, M2.kernANorm (posZ K.b) ν'' (seedZ K H q (actionForms W) j d) ≤ ENNReal.ofReal (max Cg 0 + Cv)) ∧
      ∀ h l : ℕ, 1 ≤ l → l + 2 * h = j + 2 →
        Form.wnorm ν'' (GprimeZ K H q Kq (actionForms W) h l) ≤ ENNReal.ofReal (max Cg 0 + Cv) := by
    intro H Kq W hK
    obtain ⟨hconv, hGp⟩ := hbd H q Kq (actionForms W) hK (hGI W)
    refine ⟨hconv, fun d => ?_, fun h l hl hjl => ?_⟩
    · refine (seeds_bound hV hj Cs (fun d => hCs d) hB0 H (actionForms W) (fun h l hl => hfB W h l hl)
        d).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [le_max_right Cg 0]
    · refine (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans ((hGp h l hl (by omega) (by omega)).trans
        (ENNReal.ofReal_le_ofReal ?_))
      linarith [le_max_left Cg 0]
  refine ⟨ν'', max Cg 0 + Cv, lt_min hν' (by linarith), fun H => ⟨fun m => bundle H _ _ (hm m),
    fun Winf ainf _ Kinf hK => bundle H Kinf Winf (hinf Kinf hK).1⟩⟩

end YMFlow.M2.Proofs.FlowSeries
