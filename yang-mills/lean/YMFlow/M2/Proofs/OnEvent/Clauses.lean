module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.OneStep.XM1

/-!
# OnEvent: the clauses of the conclusion which hold at every coarse field of finite support

* `sbar_smooth`: the cover terms of `S̄_{m+1}(exp(β_m^{-1/2}B))` are `C³` along the slices (x.remainder
  `EveryFieldSbar`, with `β_{m+1} ≤ β_m` from (e.rough));
* `rem_smooth`: the terms of `𝓡` are `C³` along the slices at every field (x.remainder `EveryFieldRem`);
* `cubeLift_finite`: a lifted coarse field vanishes outside a finite set of links;
* `kprime_rows`, `jmap_rows`, `polyDeriv_summable`: the sums of `PsiDerivSummable` against a field of finite
  support (the row sums of `K'` and `J`, the sums of `CKern.polyDeriv`) have finitely many nonzero terms.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open YMFlow YMFlow.M2 MeasureTheory

variable {N : ℕ} {ε : ℝ}

/-- `β_m^{-1/2} ≤ 2 β_{m+1}^{-1/2}`: the scale of `S̄_{m+1}` in (e.comparison) is admissible in
`EveryFieldSbar`. -/
theorem scale_le {K : Construction N ε} (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    F.βs m ^ (-(1 : ℝ) / 2) ≤ 2 * F.βs (m + 1) ^ (-(1 : ℝ) / 2) := by
  have h3 : (3 : ℝ) ≤ F.βs (m + 1) := (F.adm (m + 1) hm1).three_le
  have h := Real.rpow_le_rpow_of_nonpos (by linarith) (YMFlow.Lib.OneStep.beta_succ_le F hm1) (by norm_num : -(1 : ℝ) / 2 ≤ 0)
  have h0 : 0 ≤ F.βs (m + 1) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  linarith

/-- The cover terms of `S̄_{m+1}(exp(β_m^{-1/2}B))` are `C³` along the slices at every field. -/
theorem sbar_smooth {K : Construction N ε} (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ}
    (hm1 : F.Def (m + 1)) (B : Field ℤ (Lie N)) (i : F.SbarIdx (m + 1)) :
    SmoothSlicesAt 3 (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B := by
  obtain ⟨c, C, -, -, h⟩ := hR.2.2.2.2.1
  have hs : 0 ≤ F.βs m ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith [(F.adm m hm1.prev).three_le]) _
  have h6 := ((h F (m + 1) hm1 _ hs (scale_le F hm1)).1 i).smoothSlicesAt B
  exact fun k es Xs => (h6 k es Xs).of_le (by norm_num)

/-- The terms of the remainder `𝓡` of any data are `C³` along the slices at every field. -/
theorem rem_smooth {K : Construction N ε} (hR : Remainder.Stmt N ε K) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}
    (F : Flow K) {m : ℕ} (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c Cj) (A : Field ℤ (Lie N))
    (i : F.RemIdx m q) : SmoothSlicesAt 3 (F.remTerm m hm q W i) A := by
  obtain ⟨c', C', -, -, h⟩ := hR.2.2.2.2.2.2.1 q c Cj
  have h6 := ((h F m hm W).1 i).smoothSlicesAt A
  exact fun k es Xs => (h6 k es Xs).of_le (by norm_num)

/-- The links whose initial point lies in the cube of radius `R` around `o` form a finite set. -/
theorem cube_links_finite (o : Pt ℤ) (R : ℕ) : {e : Link ℤ | InCube o R e.1}.Finite := by
  have hP : {x : Pt ℤ | InCube o R x}.Finite := by
    refine (Set.Finite.pi (t := fun α => Set.Icc (o α - R) (o α + R)) fun _ => Set.finite_Icc _ _).subset ?_
    intro x hx α _
    have := abs_le.1 (hx α)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine (hP.prod (Set.finite_univ (α := Dir))).subset ?_
  intro e he
  exact ⟨he, Set.mem_univ _⟩

/-- A coarse field lifted around `o` vanishes outside a finite set of links. -/
theorem cubeLift_finite {L : ℕ+} (o : Pt ℤ) (R : ℕ) (B : Field (Torus L) (Lie N)) :
    (Function.support (cubeLift o R B)).Finite := by
  refine (cube_links_finite o R).subset ?_
  intro e he
  by_contra hc
  apply he
  simp only [cubeLift]
  rw [if_neg fun h => hc h.1]

/-- A family which vanishes where the field vanishes is summable over the links when the field has finite
support. -/
theorem summable_of_field {B : Field ℤ (Lie N)} (hB : (Function.support B).Finite) {g : Link ℤ → ℝ}
    (hg : ∀ f, B f = 0 → g f = 0) : Summable g := by
  refine summable_of_hasFiniteSupport (hB.subset ?_)
  intro f hf
  exact fun h => hf (hg f h)

/-- The row sums of `K'` against a field of finite support. -/
theorem kprime_rows {B : Field ℤ (Lie N)} (hB : (Function.support B).Finite) (Kp : Kern) (e : Link ℤ) :
    Summable fun f => (|Kp e f| + |Kp f e|) * ‖B f‖ :=
  summable_of_field hB fun f h => by simp [h]

/-- The sums of `CKern.polyDeriv` at a field of finite support have finitely many nonzero terms. -/
theorem polyDeriv_summable {Co : Type} {d : ℕ} (G : CKern Co N d) {B : Co → Lie N}
    (hB : (Function.support B).Finite) {l : ℕ} (es : Fin l → Co) (Xs : Fin l → Lie N) :
    G.PolyDerivSummable B es Xs := by
  unfold CKern.PolyDerivSummable
  refine summable_of_hasFiniteSupport ((Set.Finite.pi' fun _ => hB).subset ?_)
  intro cs hcs r
  by_contra hr
  apply hcs
  have hr' : B (cs r) = 0 := by simpa using hr
  have hlt : l + (r : ℕ) < d := by have := r.2; omega
  have hslot : derivSlots B es Xs cs ⟨l + r, hlt⟩ = (cs r, 0) := by
    have hl : ¬ (l + (r : ℕ)) < l := by omega
    have hr2 : (⟨l + (r : ℕ) - l, by omega⟩ : Fin (d - l)) = r := Fin.ext (by simp)
    simp only [derivSlots, dif_neg hl, hr2, hr']
  simp only [polyDerivTerm, abs_eq_zero]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨l + r, hlt⟩) (by rw [hslot]; simp), mul_zero]

end YMFlow.M2.Proofs.OnEvent
