module

public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import SigmaModel.Defs.Lift.Moments

/-! LiftOffsetFar. Local rotation-field expansions for the far offset estimate, L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Bg Classical LiftGrowth

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] {n : ℕ}

abbrev Letter (I : Type) (n : ℕ) := I × (Amb n →L[ℝ] Amb n)

structure LocalFields (I A : Type) [Fintype I] [DecidableEq I] (n : ℕ) where
  support : A → List (Letter I n)
  coeff : A → Letter I n → (I → Amb n) → ℝ
  smooth : ∀ a j, ContDiff ℝ (⊤ : ENat) (coeff a j)
  unit : ∀ a j, j ∈ support a → SpinSkew j.2 ∧ ‖j.2‖ ≤ 1
  pos : I → ℝ
  centre : A → ℝ
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  near : ∀ a j, j ∈ support a → |pos j.1 - centre a| ≤ radius
  vanish : ∀ a j (w : LocWord I n),
    (∃ l ∈ w, radius < |pos l.1 - centre a|) → rotWord w (coeff a j) = 0

namespace LocalFields

variable (M : LocalFields I A n)

@[expose] def along (a : A) (F : (I → Amb n) → ℝ) : (I → Amb n) → ℝ :=
  fun v => ((M.support a).map fun j => M.coeff a j v * rotWord [j] F v).sum

structure Factor (I A : Type) (n : ℕ) where
  label : A
  letter : Letter I n
  word : LocWord I n

def Factor.value (f : Factor I A n) : (I → Amb n) → ℝ :=
  rotWord f.word (M.coeff f.label f.letter)

structure Term (I A : Type) (n : ℕ) where
  factors : List (Factor I A n)
  word : LocWord I n

def Term.value (F : (I → Amb n) → ℝ) (t : Term I A n) : (I → Amb n) → ℝ :=
  fun v => (t.factors.map fun f => f.value M v).prod * rotWord t.word F v

def diffFactors (j : Letter I n) : List (Factor I A n) → List (List (Factor I A n))
  | [] => []
  | f :: fs =>
    (if |M.pos j.1 - M.centre f.label| ≤ M.radius then [{f with word := j :: f.word} :: fs]
      else []) ++ (diffFactors j fs).map (f :: ·)

def derivTerms (j : Letter I n) (t : Term I A n) : List (Term I A n) :=
  ⟨t.factors, j :: t.word⟩ :: (M.diffFactors j t.factors).map (fun fs => ⟨fs, t.word⟩)

def nextTerms (a : A) (t : Term I A n) : List (Term I A n) :=
  (M.support a).flatMap fun j => (M.derivTerms j t).map fun u =>
    {u with factors := ⟨a, j, []⟩ :: u.factors}

def expand : List A → List (Term I A n) → List (Term I A n)
  | [], ts => ts
  | a :: w, ts => (expand w ts).flatMap (M.nextTerms a)

theorem factor_smooth (f : Factor I A n) : ContDiff ℝ (⊤ : ENat) (f.value M) :=
  word_smooth _ (M.smooth _ _)

theorem prod_smooth (fs : List (Factor I A n)) :
    ContDiff ℝ (⊤ : ENat) (fun v => (fs.map fun f => f.value M v).prod) := by
  induction fs with
  | nil => simpa using contDiff_const (c := (1 : ℝ))
  | cons f fs ih => simpa using (M.factor_smooth f).mul ih

theorem term_smooth (F : (I → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (t : Term I A n) : ContDiff ℝ (⊤ : ENat) (t.value M F) :=
  (M.prod_smooth _).mul (word_smooth _ hF)

private theorem word_mul_single (j : Letter I n) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) :
    rotWord [j] (fun v => F v * G v) =
      fun v => rotWord [j] F v * G v + F v * rotWord [j] G v := by
  funext v
  simp only [rotWord, rotDeriv, fderiv_fun_mul
    (hF.differentiable (by simp)).differentiableAt
    (hG.differentiable (by simp)).differentiableAt,
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem list_sum_mul (l : List ℝ) (c : ℝ) :
    (l.map (fun x => c * x)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

theorem diffFactors_value (j : Letter I n) (fs : List (Factor I A n)) :
    rotWord [j] (fun v => (fs.map fun f => f.value M v).prod) =
      fun v => ((M.diffFactors j fs).map fun gs =>
        (gs.map fun f => f.value M v).prod).sum := by
  induction fs with
  | nil => funext v; simp [diffFactors, rotWord, rotDeriv]
  | cons f fs ih =>
    funext v
    change rotWord [j] (fun v => f.value M v *
      (fs.map fun f => f.value M v).prod) v = _
    rw [word_mul_single j (M.factor_smooth f) (M.prod_smooth fs)]
    simp only [ih, diffFactors, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.prod_cons]
    have hm := list_sum_mul
      ((M.diffFactors j fs).map fun gs => (gs.map fun f => f.value M v).prod)
      (f.value M v)
    simp only [List.map_map, Function.comp_def] at hm
    rw [hm]
    by_cases h : |M.pos j.1 - M.centre f.label| ≤ M.radius
    · simp [h, Factor.value, ← RotationWords.rotWord_append]
    · have hz := M.vanish f.label f.letter (j :: f.word)
        ⟨j, by simp, lt_of_not_ge h⟩
      have hz' : rotWord [j] (f.value M) v = 0 := by
        change rotWord [j] (rotWord f.word (M.coeff f.label f.letter)) v = 0
        rw [← RotationWords.rotWord_append]
        simpa using congrFun hz v
      simp [h, hz']

theorem derivTerms_value (j : Letter I n) (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (t : Term I A n) :
    rotWord [j] (t.value M F) =
      fun v => ((M.derivTerms j t).map fun u => u.value M F v).sum := by
  funext v
  change rotWord [j] (fun v => (t.factors.map fun f => f.value M v).prod *
    rotWord t.word F v) v = _
  rw [word_mul_single j (M.prod_smooth _) (word_smooth _ hF),
    M.diffFactors_value]
  simp only [derivTerms, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    Term.value, rotWord]
  have hm := list_sum_mul
    ((M.diffFactors j t.factors).map fun gs => (gs.map fun f => f.value M v).prod)
    (rotWord t.word F v)
  simp only [List.map_map, Function.comp_def] at hm
  have he : ((M.diffFactors j t.factors).map fun gs =>
      (gs.map fun f => f.value M v).prod * rotWord t.word F v).sum =
      rotWord t.word F v * ((M.diffFactors j t.factors).map fun gs =>
        (gs.map fun f => f.value M v).prod).sum := by
    rw [← hm]
    apply congrArg List.sum
    apply List.map_congr_left
    intro gs _
    ring
  rw [he]
  ring

private theorem sum_flatMap {B : Type} (l : List B) (f : B → List ℝ) :
    (l.flatMap f).sum = (l.map fun j => (f j).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem nextTerms_value (a : A) (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (t : Term I A n) :
    M.along a (t.value M F) =
      fun v => ((M.nextTerms a t).map fun u => u.value M F v).sum := by
  funext v
  simp only [along, nextTerms, List.map_flatMap, sum_flatMap, List.map_map,
    Function.comp_def, Term.value, List.map_cons, List.prod_cons, Factor.value]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [M.derivTerms_value j F hF t]
  simp only [Term.value, Factor.value]
  have hm := list_sum_mul
    ((M.derivTerms j t).map fun u => (u.factors.map fun f => f.value M v).prod *
      rotWord u.word F v) (M.coeff a j v)
  simp only [List.map_map, Function.comp_def, Factor.value] at hm
  rw [← hm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp only [rotWord]
  ring

theorem along_list_sum (a : A) (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (ts : List (Term I A n)) :
    M.along a (fun v => (ts.map fun t => t.value M F v).sum) =
      fun v => (ts.flatMap (M.nextTerms a) |>.map fun t => t.value M F v).sum := by
  induction ts with
  | nil => funext v; simp [along, rotWord, rotDeriv]
  | cons t ts ih =>
    have hadd : M.along a (fun v => t.value M F v +
        (ts.map fun t => t.value M F v).sum) =
        fun v => M.along a (t.value M F) v +
          M.along a (fun v => (ts.map fun t => t.value M F v).sum) v := by
      funext v
      unfold along
      have hs : ContDiff ℝ (⊤ : ENat) (fun v => (ts.map fun t => t.value M F v).sum) := by
        clear ih
        induction ts with
        | nil => simpa using contDiff_const (c := (0 : ℝ))
        | cons t ts ih => simpa using (M.term_smooth F hF t).add ih
      simp_rw [word_add [ _ ] (M.term_smooth F hF t) hs, mul_add]
      simp only [List.sum_map_add]
    simpa only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
      List.sum_append] using hadd.trans (by rw [M.nextTerms_value a F hF t, ih])

@[expose] def alongWord (F : (I → Amb n) → ℝ) : List A → (I → Amb n) → ℝ
  | [] => F
  | a :: w => M.along a (alongWord F w)

theorem expand_value (F : (I → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (ts : List (Term I A n)) (w : List A) :
    M.alongWord (fun v => (ts.map fun t => t.value M F v).sum) w =
      fun v => ((M.expand w ts).map fun t => t.value M F v).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [alongWord, ih, M.along_list_sum a F hF]
    rfl

/-- An expanded term retains all previous centres within a controlled distance of a
density letter or an initial divergence centre. -/
structure Term.Good (t : Term I A n) (labels : List A) (seeds : List ℝ) (r : ℕ) : Prop where
  size : t.factors.length ≤ r
  word_size : t.word.length ≤ r
  unit : t.word.IsUnit
  factors_good : ∀ f ∈ t.factors, f.label ∈ labels ∧ f.letter ∈ M.support f.label ∧
    f.word.length ≤ r ∧ f.word.IsUnit
  covers : ∀ a ∈ labels, ∃ x ∈ seeds ++ t.word.map (fun l => M.pos l.1),
    |M.centre a - x| ≤ 2 * r * M.radius

private theorem diffFactors_props (j : Letter I n) (fs : List (Factor I A n))
    (gs : List (Factor I A n)) (hg : gs ∈ M.diffFactors j fs) :
    gs.length = fs.length ∧
    (∀ g ∈ gs, ∃ f ∈ fs, g.label = f.label ∧ g.letter = f.letter ∧
      (g.word = f.word ∨ g.word = j :: f.word)) ∧
    ∃ f ∈ fs, |M.pos j.1 - M.centre f.label| ≤ M.radius := by
  induction fs generalizing gs with
  | nil => simp [diffFactors] at hg
  | cons f fs ih =>
    simp only [diffFactors, List.mem_append] at hg
    rcases hg with hg | hg
    · split at hg
      · rename_i h
        simp only [List.mem_singleton] at hg
        subst gs
        refine ⟨by simp, ?_, f, by simp, h⟩
        intro g hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact ⟨f, by simp, rfl, rfl, Or.inr rfl⟩
        · exact ⟨g, by simp [hmem], rfl, rfl, Or.inl rfl⟩
      · simp at hg
    · obtain ⟨us, hu, rfl⟩ := List.mem_map.mp hg
      obtain ⟨he, hf, g, hgm, hnear⟩ := ih us hu
      refine ⟨by simp [he], ?_, g, by simp [hgm], hnear⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨l, by simp, rfl, rfl, Or.inl rfl⟩
      · obtain ⟨k, hk, h₁, h₂, h₃⟩ := hf l hl
        exact ⟨k, by simp [hk], h₁, h₂, h₃⟩

theorem nextTerms_good (a : A) (t u : Term I A n) (labels : List A)
    (seeds : List ℝ) (r : ℕ) (ht : t.Good M labels seeds r)
    (hu : u ∈ M.nextTerms a t) : u.Good M (a :: labels) seeds (r + 1) := by
  obtain ⟨j, hj, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  have hjU := M.unit a j hj
  have he : (2 * (r : ℝ) * M.radius) ≤ 2 * ((r + 1 : ℕ) : ℝ) * M.radius := by
    push_cast
    nlinarith [M.radius_nonneg]
  simp only [derivTerms, List.mem_cons] at hv
  rcases hv with rfl | hv
  · refine ⟨by simpa using ht.size, by simpa using ht.word_size, ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hjU
      · exact ht.unit l hl
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨by simp, hj, by simp, by simp [LocWord.IsUnit]⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := ht.factors_good f hf
        exact ⟨by simp [h₁], h₂, by omega, h₄⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨M.pos j.1, by simp, ?_⟩
        rw [abs_sub_comm]
        have := M.near b j hj
        push_cast
        nlinarith [M.radius_nonneg, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) M.radius_nonneg]
      · obtain ⟨x, hx, hxd⟩ := ht.covers b hb
        refine ⟨x, ?_, hxd.trans he⟩
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hx ⊢
        tauto
  · obtain ⟨gs, hg, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hlen, hkeep, f, hf, hdist⟩ := M.diffFactors_props j t.factors gs hg
    refine ⟨by simpa [hlen] using ht.size, ht.word_size.trans (Nat.le_succ _),
      ht.unit, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨by simp, hj, by simp, by simp [LocWord.IsUnit]⟩
      · obtain ⟨k, hk, h₁, h₂, h₃⟩ := hkeep g hg
        obtain ⟨hk₁, hk₂, hk₃, hk₄⟩ := ht.factors_good k hk
        refine ⟨by simp [h₁, hk₁], by rwa [h₁, h₂], ?_, ?_⟩
        · rcases h₃ with h | h <;> simp [h] <;> omega
        · rcases h₃ with h | h
          · rwa [h]
          · rw [h]
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl
            · exact hjU
            · exact hk₄ l hl
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨x, hx, hxd⟩ := ht.covers f.label (ht.factors_good f hf).1
        refine ⟨x, hx, ?_⟩
        have hn := M.near b j hj
        have h := abs_add_le (M.centre b - M.pos j.1)
          (M.pos j.1 - M.centre f.label + (M.centre f.label - x))
        have h' := abs_add_le (M.pos j.1 - M.centre f.label) (M.centre f.label - x)
        rw [abs_sub_comm (M.centre b) _] at h
        rw [show M.centre b - M.pos j.1 +
          (M.pos j.1 - M.centre f.label + (M.centre f.label - x)) =
            M.centre b - x by ring] at h
        push_cast
        linarith
      · obtain ⟨x, hx, hxd⟩ := ht.covers b hb
        exact ⟨x, hx, hxd.trans he⟩

theorem expand_good (w : List A) (ts : List (Term I A n)) (labels : List A)
    (seeds : List ℝ) (r : ℕ) (ht : ∀ t ∈ ts, t.Good M labels seeds r)
    (t : Term I A n) (hm : t ∈ M.expand w ts) :
    t.Good M (w ++ labels) seeds (r + w.length) := by
  induction w generalizing t with
  | nil => simpa [expand] using ht t hm
  | cons a w ih =>
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.mp hm
    have h := M.nextTerms_good a u t (w ++ labels) seeds (r + w.length)
      (ih u hu) hv
    simpa [Nat.add_assoc] using h

private theorem diffFactors_length (j : Letter I n) (fs : List (Factor I A n)) :
    (M.diffFactors j fs).length ≤ fs.length := by
  induction fs with
  | nil => simp [diffFactors]
  | cons f fs ih =>
    simp only [diffFactors, List.length_append, List.length_map, List.length_cons]
    split <;> simp <;> omega

private theorem length_flatMap_le {B C : Type} (l : List B) (f : B → List C) (k : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    exact (add_le_add (hf a (by simp)) (ih fun x hx => hf x (by simp [hx]))).trans_eq
      (by omega)

theorem nextTerms_length (a : A) (t : Term I A n) :
    (M.nextTerms a t).length ≤ (M.support a).length * (t.factors.length + 1) := by
  apply length_flatMap_le
  intro j _
  simpa [derivTerms] using M.diffFactors_length j t.factors

theorem expand_length (w : List A) (ts : List (Term I A n)) (labels : List A)
    (seeds : List ℝ) (r k R : ℕ) (hR : r + w.length ≤ R)
    (ht : ∀ t ∈ ts, t.Good M labels seeds r)
    (hk : ∀ a, (M.support a).length ≤ k) :
    (M.expand w ts).length ≤ ts.length * (k * (R + 1)) ^ w.length := by
  induction w with
  | nil => simp [expand]
  | cons a w ih =>
    have hR' : r + w.length ≤ R := by simp at hR; omega
    have hs : ∀ t ∈ M.expand w ts, (M.nextTerms a t).length ≤ k * (R + 1) := by
      intro t hm
      have h := (M.expand_good w ts labels seeds r ht t hm).size
      exact (M.nextTerms_length a t).trans
        (Nat.mul_le_mul (hk a) (by omega))
    calc
      _ ≤ (M.expand w ts).length * (k * (R + 1)) := length_flatMap_le _ _ _ hs
      _ ≤ ts.length * (k * (R + 1)) ^ w.length * (k * (R + 1)) :=
        Nat.mul_le_mul_right _ (ih hR')
      _ = _ := by simp [pow_succ, Nat.mul_assoc]

private theorem along_smooth (a : A) {F : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (M.along a F) := by
  unfold along
  induction M.support a with
  | nil => simpa using contDiff_const (c := (0 : ℝ))
  | cons j js ih => simpa using ((M.smooth a j).mul (word_smooth [j] hF)).add ih

private theorem along_sub (a : A) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) :
    M.along a (fun v => F v - G v) =
      fun v => M.along a F v - M.along a G v := by
  funext v
  simp only [along, word_sub _ hF hG, mul_sub]
  induction M.support a with
  | nil => simp
  | cons j js ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

theorem alongWord_smooth (w : List A) {F : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (M.alongWord F w) := by
  induction w with
  | nil => exact hF
  | cons a w ih => exact M.along_smooth a ih

theorem alongWord_sub (w : List A) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) :
    M.alongWord (fun v => F v - G v) w =
      fun v => M.alongWord F w v - M.alongWord G w v := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [alongWord, ih, M.along_sub a (M.alongWord_smooth w hF) (M.alongWord_smooth w hG)]
    rfl

theorem alongWord_append (F : (I → Amb n) → ℝ) (w v : List A) :
    M.alongWord F (w ++ v) = M.alongWord (M.alongWord F v) w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append, alongWord, ih]

@[expose] def divergence (a : A) : (I → Amb n) → ℝ :=
  fun v => ((M.support a).map fun j => rotWord [j] (M.coeff a j) v).sum

def divTerms (a : A) : List (Term I A n) :=
  (M.support a).map fun j => ⟨[⟨a, j, [j]⟩], []⟩

theorem divTerms_value (a : A) :
    M.divergence a = fun v => ((M.divTerms a).map fun t => t.value M (fun _ => 1) v).sum := by
  funext v
  simp [divergence, divTerms, Term.value, Factor.value, rotWord, Function.comp_def]

theorem divTerms_good (a : A) (t : Term I A n) (ht : t ∈ M.divTerms a) :
    t.Good M [a] [M.centre a] 1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
  refine ⟨by simp, by simp, by simp [LocWord.IsUnit], ?_, ?_⟩
  · intro f hf
    have he := List.mem_singleton.mp hf
    subst f
    refine ⟨by simp, hj, by simp, ?_⟩
    intro l hl
    rw [List.mem_singleton.mp hl]
    exact M.unit a j hj
  · intro b hb
    rw [List.mem_singleton.mp hb]
    exact ⟨M.centre a, by simp, by simp [M.radius_nonneg]⟩

theorem seed_good (t : Term I A n)
    (ht : t ∈ ([⟨[], []⟩] : List (Term I A n))) : t.Good M [] [] 0 := by
  rw [List.mem_singleton.mp ht]
  exact ⟨by simp, by simp, by simp [LocWord.IsUnit], by simp, by simp⟩

private theorem word_const (v : ℝ) (w : LocWord I n) (hw : w ≠ []) :
    rotWord w (fun _ => v) = 0 := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    by_cases he : w = []
    · subst w; funext q; simp [rotWord, rotDeriv]
    · rw [rotWord, ih he]
      funext q
      simp [rotDeriv, show (0 : (I → Amb n) → ℝ) = fun _ => 0 from rfl]

theorem divergence_far_zero (a z : A) (w : List A) (hz : z ∈ w)
    (hd : 2 * ((w.length + 1 : ℕ) : ℝ) * M.radius < |M.centre z - M.centre a|) :
    M.alongWord (M.divergence a) w = 0 := by
  rw [M.divTerms_value, M.expand_value _ contDiff_const]
  funext v
  have ht : ∀ t ∈ M.expand w (M.divTerms a),
      t.value M (fun _ => 1) v = 0 := by
    intro t ht
    have hg := M.expand_good w (M.divTerms a) [a] [M.centre a] 1
      (M.divTerms_good a) t ht
    have hne : t.word ≠ [] := by
      intro he
      obtain ⟨x, hx, hxd⟩ := hg.covers z (List.mem_append_left _ hz)
      simp only [he, List.map_nil, List.append_nil, List.mem_singleton] at hx
      subst x
      rw [Nat.add_comm 1] at hxd
      linarith
    simp [Term.value, word_const _ _ hne]
  have he : ((M.expand w (M.divTerms a)).map fun t => t.value M (fun _ => 1) v) =
      ((M.expand w (M.divTerms a)).map fun _ => (0 : ℝ)) := List.map_congr_left ht
  rw [he]
  simp

theorem density_word_far (t : Term I A n) (labels : List A) (r : ℕ)
    (ht : t.Good M labels [] r) {a z : A} (ha : a ∈ labels) (hz : z ∈ labels)
    {δ : ℝ} (hd : 4 * r * M.radius + δ ≤ |M.centre z - M.centre a|) :
    ∃ l ∈ t.word, ∃ k ∈ t.word, δ ≤ |M.pos l.1 - M.pos k.1| := by
  obtain ⟨x, hx, hxd⟩ := ht.covers z hz
  obtain ⟨y, hy, hyd⟩ := ht.covers a ha
  simp only [List.nil_append] at hx hy
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
  refine ⟨l, hl, k, hk, ?_⟩
  have h := abs_add_le (M.centre z - M.pos l.1)
    (M.pos l.1 - M.pos k.1 + (M.pos k.1 - M.centre a))
  have h' := abs_add_le (M.pos l.1 - M.pos k.1) (M.pos k.1 - M.centre a)
  rw [abs_sub_comm (M.pos k.1) _] at h'
  rw [show M.centre z - M.pos l.1 + (M.pos l.1 - M.pos k.1 +
    (M.pos k.1 - M.centre a)) = M.centre z - M.centre a by ring] at h
  linarith

open MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω]

private theorem term_bound (F : (I → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) (t : Term I A n) (labels : List A) (r : ℕ)
    (ht : t.Good M labels [] r) {P : ℝ} (hP : 1 ≤ P)
    (hjet : ∀ a j (w : LocWord I n), w.length ≤ r → w.IsUnit →
      ∀ q : Config I n, |rotWord w (M.coeff a j) (ambientConfig q)| ≤ P)
    (v : Ω → Config I n) (hv : Measurable (fun ω => ambientConfig (v ω)))
    (μ : Measure Ω) (p : ℝ≥0∞) :
    eLpNorm (fun ω => t.value M F (ambientConfig (v ω))) p μ ≤
      ENNReal.ofReal (P ^ r) *
        eLpNorm (fun ω => rotWord t.word F (ambientConfig (v ω))) p μ := by
  have hp : 0 ≤ P := by linarith
  have hs : ∀ ω, ‖t.value M F (ambientConfig (v ω))‖ ≤
      ‖(P ^ r) * rotWord t.word F (ambientConfig (v ω))‖ := by
    intro ω
    simp only [Term.value, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp _)]
    have hprod (fs : List (Factor I A n))
        (hf : ∀ f ∈ fs, |f.value M (ambientConfig (v ω))| ≤ P) :
        |(fs.map fun f => f.value M (ambientConfig (v ω))).prod| ≤ P ^ fs.length := by
      induction fs with
      | nil => simp
      | cons f fs ih =>
        simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ]
        rw [mul_comm]
        exact mul_le_mul (ih (fun g hg => hf g (by simp [hg]))) (hf f (by simp))
          (abs_nonneg _) (pow_nonneg hp _)
    have hl : |(t.factors.map fun f => f.value M (ambientConfig (v ω))).prod| ≤ P ^ r :=
      (hprod t.factors (fun f hf => by
        obtain ⟨_, _, hlen, hu⟩ := ht.factors_good f hf
        exact hjet f.label f.letter f.word hlen hu (v ω))).trans
        (pow_le_pow_right₀ hP ht.size)
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  refine (eLpNorm_mono ((M.term_smooth F hF t).continuous.measurable.comp
    hv).aestronglyMeasurable hs).trans_eq ?_
  change eLpNorm ((P ^ r) • fun ω => rotWord t.word F (ambientConfig (v ω))) p μ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (pow_nonneg hp _)]

private theorem eLpNorm_list_sum_le (p : ℝ≥0∞) (hp : 1 ≤ p) (μ : Measure Ω)
    (fs : List (Ω → ℝ)) :
    eLpNorm (fun ω => (fs.map fun f => f ω).sum) p μ ≤
      (fs.map fun f => eLpNorm f p μ).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : eLpNorm (f + fun ω => (fs.map fun f => f ω).sum) p μ ≤
        eLpNorm f p μ + eLpNorm (fun ω => (fs.map fun f => f ω).sum) p μ :=
      eLpNorm_add_le hp
    exact h.trans (add_le_add_right ih _)

/-- A long offset forces a separated action word. The polynomial combinatorial cost is
uniform in the number of sites, provided every column has uniformly bounded support. -/
theorem far_bound (F : (I → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (a z : A) (w : List A) (hz : z ∈ w) {δ : ℝ} (hδ : 0 < δ)
    (hd : 4 * ((w.length + 1 : ℕ) : ℝ) * M.radius + δ ≤
      |M.centre z - M.centre a|)
    {P : ℝ} (hP : 1 ≤ P) (k : ℕ) (hk : ∀ a, (M.support a).length ≤ k)
    (hjet : ∀ a j (u : LocWord I n), u.length ≤ w.length + 1 → u.IsUnit →
      ∀ q : Config I n, |rotWord u (M.coeff a j) (ambientConfig q)| ≤ P)
    (v : Ω → Config I n) (hv : Measurable (fun ω => ambientConfig (v ω)))
    (μ : Measure Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (B : ℝ≥0∞)
    (hact : ∀ u : LocWord I n, u.length ≤ w.length + 1 → u.IsUnit →
      (∃ l ∈ u, ∃ j ∈ u, δ ≤ |M.pos l.1 - M.pos j.1|) →
      eLpNorm (fun ω => rotWord u F (ambientConfig (v ω))) p μ ≤ B) :
    eLpNorm (fun ω => M.alongWord (fun q => M.along a F q - M.divergence a q) w
      (ambientConfig (v ω))) p μ ≤
      ((k * (w.length + 2) : ℕ) : ℝ≥0∞) ^ (w.length + 1) *
        ENNReal.ofReal (P ^ (w.length + 1)) * B := by
  let r := w.length + 1
  have hdiv : M.alongWord (M.divergence a) w = 0 := by
    apply M.divergence_far_zero a z w hz
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) M.radius_nonneg]
  have hds : ContDiff ℝ (⊤ : ENat) (M.divergence a) := by
    rw [M.divTerms_value]
    induction M.divTerms a with
    | nil => simpa using contDiff_const (c := (0 : ℝ))
    | cons t ts ih => simpa using (M.term_smooth _ contDiff_const t).add ih
  rw [M.alongWord_sub w (M.along_smooth a hF) hds, hdiv]
  simp only [Pi.zero_apply, sub_zero]
  change eLpNorm (fun ω => M.alongWord (M.alongWord F [a]) w (ambientConfig (v ω))) p μ ≤ _
  rw [← M.alongWord_append]
  let ts := M.expand (w ++ [a]) [⟨[], []⟩]
  have he : M.alongWord F (w ++ [a]) = fun q => (ts.map fun t => t.value M F q).sum := by
    have h := M.expand_value F hF [⟨[], []⟩] (w ++ [a])
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Term.value, List.prod_nil, one_mul, rotWord] using h
  rw [he]
  have hg : ∀ t ∈ ts, t.Good M (w ++ [a]) [] r := by
    intro t ht
    have h := M.expand_good (w ++ [a]) [⟨[], []⟩] [] [] 0 M.seed_good t ht
    simpa [r] using h
  have hlen : ts.length ≤ (k * (r + 1)) ^ r := by
    simpa [ts, r] using
      M.expand_length (w ++ [a]) [⟨[], []⟩] [] [] 0 k r (by simp [r]) M.seed_good hk
  have hb (t : Term I A n) (ht : t ∈ ts) :
      eLpNorm (fun ω => t.value M F (ambientConfig (v ω))) p μ ≤
        ENNReal.ofReal (P ^ r) * B := by
    have ht' := hg t ht
    refine (M.term_bound F hF t _ r ht' hP hjet v hv μ p).trans ?_
    gcongr
    exact hact _ ht'.word_size ht'.unit
      (M.density_word_far t _ r ht' (by simp) (List.mem_append_left _ hz) hd)
  have hs := eLpNorm_list_sum_le p hp μ (ts.map fun t ω => t.value M F (ambientConfig (v ω)))
  simp only [List.map_map, Function.comp_def] at hs
  refine hs.trans ?_
  have hs' := List.sum_le_length_nsmul
    (ts.map fun t => eLpNorm (fun ω => t.value M F (ambientConfig (v ω))) p μ)
    (ENNReal.ofReal (P ^ r) * B) (by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hb t ht)
  simp only [List.length_map, nsmul_eq_mul] at hs'
  refine hs'.trans ?_
  rw [mul_assoc, ← Nat.cast_pow]
  gcongr

end LocalFields
end
end SigmaModel.LiftOffsetFar
