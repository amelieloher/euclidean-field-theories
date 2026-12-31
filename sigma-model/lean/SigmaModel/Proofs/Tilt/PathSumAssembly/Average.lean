module

public import SigmaModel.Proofs.Tilt.PathSumAssembly.Anchor

/-!
# Bookkeeping for the assembly of `TiltPathSum`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.Tilt.PathSumAsm

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

theorem step_depth {i j : ℕ} (hi : i ≤ s.J) (hj : j ≤ s.J) (l : Fin s.J) :
    l ∈ stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj) ↔
      j < s.J-l.val ∧ s.J-l.val ≤ i := by
  rw [mem_stepsIn]
  unfold Cal.levelAt
  rw [Fin.le_def, Fin.le_def]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have := l.isLt
  omega

/-- Steps are indexed by the depth of their input. -/
theorem prod_steps {i j : ℕ} (hi : i ≤ s.J) (hj : j ≤ s.J) (f : ℕ → ℝ) :
    ∏ l ∈ stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj), f (s.J-l.val) =
      ∏ d ∈ Finset.Ioc j i, f d := by
  refine Finset.prod_bij (fun l _ => s.J-l.val) (fun l hl => ?_) (fun a _ b _ h => ?_)
    (fun d hd => ?_) (fun l _ => rfl)
  · exact Finset.mem_Ioc.mpr ((step_depth hi hj l).mp hl)
  · have := a.isLt; have := b.isLt
    exact Fin.ext (by have h' : s.J-a.val = s.J-b.val := h; omega)
  · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hd
    refine ⟨⟨s.J-d, by omega⟩, (step_depth hi hj _).mpr ?_, ?_⟩
    · change j < s.J-(s.J-d) ∧ s.J-(s.J-d) ≤ i
      omega
    · change s.J-(s.J-d) = d
      omega

theorem card_steps {i j : ℕ} (hi : i ≤ s.J) (hj : j ≤ s.J) :
    (stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj)).card ≤ i := by
  have h : (stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj)).card ≤ (Finset.Ioc j i).card := by
    refine Finset.card_le_card_of_injOn (fun l => s.J-l.val) (fun l hl => ?_) fun a _ b _ h => ?_
    · exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ((step_depth hi hj l).mp hl))
    · have := a.isLt; have := b.isLt
      exact Fin.ext (by have h' : s.J-a.val = s.J-b.val := h; omega)
  rw [Nat.card_Ioc] at h
  omega

/-- An offset as an integer. -/
def off (u : ZMod 0) : ℤ := u

theorem mem_offsetBox {N : ℕ} {a : Site 0 0} : a ∈ offsetBox N ↔
    ((-(N:ℤ) ≤ off a.1 ∧ off a.1 ≤ N) ∧ (-(N:ℤ) ≤ off a.2 ∧ off a.2 ≤ N)) := by
  unfold offsetBox
  exact Finset.mem_product.trans (and_congr Finset.mem_Icc Finset.mem_Icc)

theorem offsetBox_mono {N N' : ℕ} (h : N ≤ N') {a : Site 0 0} (ha : a ∈ offsetBox N) :
    a ∈ offsetBox N' := by
  rw [mem_offsetBox] at ha ⊢
  have : (N:ℤ) ≤ N' := by exact_mod_cast h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ha.1.1, ha.1.2, ha.2.1, ha.2.2]

theorem mem_offsetRadius (A : Finset (Site 0 0)) {a : Site 0 0} (ha : a ∈ A) :
    a ∈ offsetBox (offsetRadius A) := by
  have h : max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs ≤ offsetRadius A :=
    Finset.le_sup (f := fun a : Site 0 0 => max a.1.valMinAbs.natAbs a.2.valMinAbs.natAbs) ha
  rw [mem_offsetBox]
  have h1 : (off a.1).natAbs ≤ offsetRadius A := (le_max_left _ _).trans h
  have h2 : (off a.2).natAbs ≤ offsetRadius A := (le_max_right _ _).trans h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

theorem pathRadius_mono {L : ℕ} (hL : 1 ≤ L) (ρ m d₀ j : ℕ) {k i : ℕ} (h : k ≤ i) :
    pathRadius L ρ m d₀ j k ≤ pathRadius L ρ m d₀ j i := by
  unfold pathRadius
  have hm : Monotone fun n : ℕ => (Nat.rec d₀ (fun _ d => L * (d + ρ*m + 1)) n : ℕ) := by
    refine monotone_nat_of_le_succ fun n => ?_
    change (Nat.rec d₀ (fun _ d => L * (d + ρ*m + 1)) n : ℕ) ≤
      L * ((Nat.rec d₀ (fun _ d => L * (d + ρ*m + 1)) n : ℕ) + ρ*m + 1)
    nlinarith [Nat.zero_le (ρ*m)]
  exact hm (Nat.sub_le_sub_right h j)

/-- The offsets of a path which starts at an offset of `A`. -/
theorem path_offsets (hBox : TiltPathBoxes.Stmt)
    (hblock : ∀ l, (D.steps true l).data.block = (s.grid hs true l).index)
    {i j : ℕ} (hi : i ≤ s.J) (hj : j ≤ s.J) (hij : j ≤ i) (hL : 1 ≤ s.L) (ρ m : ℕ)
    (hρ : ∀ l ∈ stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj),
      letI := (D.steps true l).order
      let d := (D.steps true l).data
      ∀ y, ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
        siteDist ((s.grid hs true l).index z) y ≤ ρ*A.card)
    (A : Finset (Site 0 0)) {a : Site 0 0} (ha : a ∈ A) (o : s.LevelSite true (Fin.last s.J))
    {γ : BlockPath s hs} (hγ : IsPath D (Cal.levelAt s i hi) (Cal.levelAt s j hj) m γ)
    (hγ2 : γ.1 (Cal.levelAt s j hj) = placed s.L j o a) :
    ∃ b : Fin (s.J+1) → Site 0 0, ∀ k, Cal.levelAt s i hi ≤ k → k ≤ Cal.levelAt s j hj →
      b k ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) j i) ∧
        γ.1 k = placed s.L (s.J-k.val) o (b k) := by
  have hlo : Cal.levelAt s i hi ≤ Cal.levelAt s j hj := by change s.J-i ≤ s.J-j; omega
  have hj' : s.J-(Cal.levelAt s j hj).val = j := by change s.J-(s.J-j) = j; omega
  obtain ⟨-, h⟩ := hBox s hs D hblock ρ m (offsetRadius A) _ _ hlo hρ o
  have hstart : γ.1 (Cal.levelAt s j hj) ∈ pathBox s ρ m (offsetRadius A)
      (s.J-(Cal.levelAt s j hj).val) o (Cal.levelAt s j hj) := by
    refine ⟨a, ?_, by rw [hγ2, hj']⟩
    have h0 : pathRadius s.L ρ m (offsetRadius A) (s.J-(Cal.levelAt s j hj).val)
        (s.J-(Cal.levelAt s j hj).val) = offsetRadius A := by
      unfold pathRadius; rw [Nat.sub_self]; rfl
    rw [h0]; exact mem_offsetRadius A ha
  have hex : ∀ k : Fin (s.J+1), ∃ b : Site 0 0, Cal.levelAt s i hi ≤ k →
      k ≤ Cal.levelAt s j hj → b ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) j i) ∧
        γ.1 k = placed s.L (s.J-k.val) o b := by
    intro k
    by_cases hkk : Cal.levelAt s i hi ≤ k ∧ k ≤ Cal.levelAt s j hj
    · obtain ⟨b, hb, hb'⟩ := h γ hγ hstart k hkk.1 hkk.2
      refine ⟨b, fun _ _ => ⟨?_, hb'⟩⟩
      rw [hj'] at hb
      refine offsetBox_mono (pathRadius_mono hL _ _ _ _ ?_) hb
      have h1 : s.J-i ≤ k.val := hkk.1
      omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hkk⟩
  choose b hb using hex
  exact ⟨b, hb⟩

/-- The bounds of `TiltExceptionalCount` for the steps of the chain, with the constants of one
rule set. -/
theorem exceptional_step {r : Cal.Rules} (hD : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hExc : ∀ (g : Grid), g.Legal → ∀ [LinearOrder g.TestLabel], ∀ n : ℕ,
      ∀ d : Hist.StepData g.X g.Y g.Y g.TestLabel n,
      Hist.RuleProperties d r.Cmove r.Pmove r.cDrop r.cPath → d.block = g.index →
      let M := Nat.ceil (C'*(1+Real.log d.b)^P')
      ∀ y : g.Y, ∀ a : ℕ, 1 ≤ a →
        (∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
          (componentChildren d A).card) ≤ (2*M^2)^a ∧
        ∀ A ∈ connectedTouching d y, A.card = a →
          ∀ z ∈ componentChildren d A, siteDist (g.index z) y ≤ M*a) (l : Fin s.J) :
    letI := (D.steps true l).order
    let d := (D.steps true l).data
    let M := Nat.ceil (C'*(1+Real.log (D.b l.val))^P')
    ∀ y, (∀ a : ℕ, 1 ≤ a →
      ((∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
        (componentChildren d A).card : ℕ) : ℝ) ≤ (2*(M:ℝ)^2)^a) ∧
      ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
        siteDist ((s.grid hs true l).index z) y ≤ M*A.card := by
  let := (D.steps true l).order
  intro d M y
  have hstep := (hD.2.2.2.2.2.2.1 true).2.2.1 l
  have h := hExc (s.grid hs true l) (hD.2.2.2.2.2.2.2.2.1 true l).1 s.n d hstep.1 hstep.2.2.1.1
  have hb : d.b = D.b l.val := hstep.2.2.2.2.1
  rw [hb] at h
  refine ⟨fun a ha => ?_, fun A hA z hz => ?_⟩
  · have h2 := (h y a ha).1
    exact_mod_cast h2
  · have h1 := hA
    simp only [connectedTouching, Finset.mem_filter] at h1
    obtain ⟨-, -, lab, hlab, -⟩ := h1
    exact (h y A.card (Finset.card_pos.mpr ⟨lab, hlab⟩)).2 A hA rfl z hz

theorem final_number {a Cw e B δ : ℝ} (ha : 0 < a) (hB : 0 < B) :
    a*(2*(Cw*e + B*(δ/(2*a*B)))) = 2*Cw*a*e + δ := by
  field_simp

/-- The product of the counts of the steps, written in the depth. -/
theorem prod_steps_strengths {i j : ℕ} (hi : i ≤ s.J) (hj : j ≤ s.J) (f : ℝ → ℝ) :
    ∏ l ∈ stepsIn s (Cal.levelAt s i hi) (Cal.levelAt s j hj), f (D.b l.val) =
      ∏ d ∈ Finset.Ioc j i, f (D.b ((s.J-d : ℕ))) := by
  rw [← prod_steps hi hj fun d => f (D.b ((s.J-d : ℕ)))]
  refine Finset.prod_congr rfl fun l _ => ?_
  have h4 : s.J-(s.J-l.val) = l.val := by have := l.isLt; omega
  exact congrArg (fun k : ℕ => f (D.b k)) h4.symm

/-- The bound of the number of paths. -/
theorem prod_le_pow {ι : Type*} (S : Finset ι) (f : ι → ℝ) (B : ℝ) (hB : 1 ≤ B) (n : ℕ)
    (hn : S.card ≤ n) (h0 : ∀ l ∈ S, 0 ≤ f l) (h : ∀ l ∈ S, f l ≤ B) : ∏ l ∈ S, f l ≤ B^n := by
  calc ∏ l ∈ S, f l ≤ ∏ _l ∈ S, B := by gcongr with l hl; exacts [h0, h l hl]
    _ = B^S.card := by rw [Finset.prod_const]
    _ ≤ B^n := pow_le_pow_right₀ hB hn

/-- The average over the anchors, term by term. -/
theorem average_paths {ι κ : Type*} [Fintype ι] (I : ι → ℝ≥0∞) (A : Finset κ)
    {Γ : Type*} (S : κ → Finset Γ) (J : ι → Γ → ℝ≥0∞) (N : ℝ≥0∞) (M : Γ → ℝ) (η T Nm : ℝ)
    (hM : ∀ a ∈ A, ∀ γ ∈ S a, 0 ≤ M γ) (hη : 0 ≤ η)
    (hI : ∀ x, I x ≤ ∑ a ∈ A, 2 * ∑ γ ∈ S a, J x γ)
    (hJ : ∀ a ∈ A, ∀ γ ∈ S a, (∑ x, J x γ) / N ≤ ENNReal.ofReal (M γ + η))
    (hT : ∀ a ∈ A, ∑ γ ∈ S a, M γ ≤ T) (hNm : ∀ a ∈ A, ((S a).card : ℝ) ≤ Nm) :
    (∑ x, I x) / N ≤ ENNReal.ofReal (A.card * (2*(T + Nm*η))) := by
  calc (∑ x, I x) / N ≤ (∑ x, ∑ a ∈ A, 2 * ∑ γ ∈ S a, J x γ) / N :=
        ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ => hI x) _
    _ = ∑ a ∈ A, 2 * ∑ γ ∈ S a, (∑ x, J x γ) / N := by
        rw [Finset.sum_comm, ENNReal.div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
        rw [ENNReal.div_eq_inv_mul]
    _ ≤ ∑ a ∈ A, ENNReal.ofReal (2*(T + Nm*η)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        calc 2 * ∑ γ ∈ S a, (∑ x, J x γ) / N ≤
              2 * ∑ γ ∈ S a, ENNReal.ofReal (M γ + η) := by
                gcongr with γ hγ; exact hJ a ha γ hγ
          _ = 2 * ENNReal.ofReal (∑ γ ∈ S a, (M γ + η)) := by
                rw [ENNReal.ofReal_sum_of_nonneg fun γ hγ => add_nonneg (hM a ha γ hγ) hη]
          _ ≤ 2 * ENNReal.ofReal (T + Nm*η) := by
                gcongr
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                exact add_le_add (hT a ha) (mul_le_mul_of_nonneg_right (hNm a ha) hη)
          _ = _ := by rw [ENNReal.ofReal_mul zero_le_two]; simp
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

end
end SigmaModel.Tilt.PathSumAsm
