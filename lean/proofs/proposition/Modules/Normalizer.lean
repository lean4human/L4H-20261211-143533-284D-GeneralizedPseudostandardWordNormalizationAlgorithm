import Mathlib
import D5.S1.Words.Palindromes.PseudopalindromicNormalization

namespace Normalize

abbrev Code := ℕ × List ℕ

def reflect (table word : List ℕ) : List ℕ :=
  (word.map fun i => table.getD i 0).reverse

theorem reflect_prim : Primrec₂ reflect :=
  (Primrec.list_reverse.comp
    (Primrec.list_map Primrec.snd
      (Primrec.to₂ ((Primrec.list_getD 0).comp
        (Primrec.fst.comp Primrec.fst) Primrec.snd)))).to₂

def extend (table word : List ℕ) (k : ℕ) : List ℕ :=
  word ++ reflect table (word.take k)

theorem extend_prim : Primrec₂ (fun (p : List ℕ × List ℕ) k => extend p.1 p.2 k) :=
  (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
    (reflect_prim.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂

def close (table word : List ℕ) : List ℕ :=
  let k := (List.range (word.length + 1)).findIdx
    fun k => reflect table (extend table word k) == extend table word k
  extend table word k

theorem close_prim : Primrec₂ close := by
  change Primrec (fun p : List ℕ × List ℕ => close p.1 p.2)
  unfold close
  refine extend_prim.comp Primrec.id (Primrec.list_findIdx ?_ ?_)
  · exact Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  · change Primrec (fun p : (List ℕ × List ℕ) × ℕ =>
        reflect p.1.1 (extend p.1.1 p.1.2 p.2) == extend p.1.1 p.1.2 p.2)
    have hx := extend_prim.comp
      (Primrec.fst : Primrec (fun p : (List ℕ × List ℕ) × ℕ => p.1)) Primrec.snd
    exact (Primrec.beq.comp (reflect_prim.comp (Primrec.fst.comp Primrec.fst) hx) hx).of_eq
      fun _ => by simp

def write (word : List ℕ) (step : Code) : List ℕ :=
  close step.2 (word ++ [step.1])

theorem write_prim : Primrec₂ write :=
  (close_prim.comp (Primrec.snd.comp Primrec.snd)
    (Primrec.list_concat.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂

def generate (input : List Code) : List ℕ :=
  input.foldl write []

theorem generate_prim : Primrec generate :=
  Primrec.list_foldl Primrec.id (Primrec.const [])
    (Primrec.to₂ (write_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

def tables (d : ℕ) : List (List ℕ) :=
  (List.range d).foldl
    (fun rows _ => rows.flatMap fun row => (List.range d).map (fun i => i :: row)) [[]]

theorem tables_prim : Primrec tables := by
  unfold tables
  refine Primrec.list_foldl (h := fun d pair =>
    pair.1.flatMap fun row => (List.range d).map (fun i => i :: row))
    Primrec.list_range (Primrec.const [[]]) ?_
  exact (Primrec.list_flatMap (Primrec.fst.comp Primrec.snd)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂).to₂

def involutiveTable (table : List ℕ) : Bool :=
  table.map (fun i => table.getD i 0) == List.range table.length

theorem involutiveTable_prim : Primrec involutiveTable := by
  unfold involutiveTable
  exact (Primrec.beq.comp
    (Primrec.list_map Primrec.id (Primrec.list_getD 0))
    (Primrec.list_range.comp Primrec.list_length)).of_eq fun _ => by simp

def certifies (word : List ℕ) (table : List ℕ) : Bool :=
  involutiveTable table && decide (reflect table word = word)

theorem certifies_prim : Primrec₂ certifies := by
  unfold certifies
  exact (Primrec.and.comp (involutiveTable_prim.comp Primrec.snd)
    ((Primrec.eq.comp (reflect_prim.comp Primrec.snd Primrec.fst) Primrec.fst).decide)).to₂


def firstValid (word : List ℕ) (allTables : List (List ℕ)) : Option (List ℕ) :=
  allTables[(allTables.findIdx (certifies word))]?

theorem firstValid_prim : Primrec₂ firstValid :=
  (Primrec.list_getElem?.comp Primrec.snd
    (Primrec.list_findIdx Primrec.snd
      (certifies_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂

def pseudoCandidate (word : List ℕ) (allTables : List (List ℕ)) (k : ℕ) : Option ℕ :=
  if (firstValid (word.take k) allTables).isSome then some k else none

theorem pseudoCandidate_prim :
    Primrec₂ (fun (p : List ℕ × List (List ℕ)) k => pseudoCandidate p.1 p.2 k) := by
  unfold pseudoCandidate
  let index : Primrec (fun p : (List ℕ × List (List ℕ)) × ℕ => p.2) := Primrec.snd
  have hfind := firstValid_prim.comp
    (Primrec.list_take.comp index (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst)
  exact (Primrec.cond (Primrec.option_isSome.comp hfind)
    (Primrec.option_some.comp index) (Primrec.const none)).to₂.of_eq
    fun _ _ => by cases firstValid _ _ <;> rfl

def pseudoLengths (word : List ℕ) (allTables : List (List ℕ)) : List ℕ :=
  (List.range (word.length + 1)).filterMap (pseudoCandidate word allTables)

theorem pseudoLengths_prim : Primrec₂ pseudoLengths :=
  (Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
    (pseudoCandidate_prim.comp
      (Primrec.fst : Primrec (fun p : (List ℕ × List (List ℕ)) × ℕ => p.1))
      Primrec.snd).to₂).to₂

def matchingTable (source target : List ℕ) (allTables : List (List ℕ)) : Option (List ℕ) :=
  allTables[(allTables.findIdx (fun table =>
    involutiveTable table && decide (close table source = target)))]?

theorem matchingTable_prim :
    Primrec₂ (fun (p : List ℕ × List ℕ) ts => matchingTable p.1 p.2 ts) := by
  unfold matchingTable
  refine (Primrec.list_getElem?.comp Primrec.snd
    (Primrec.list_findIdx (p := fun (p : (List ℕ × List ℕ) × List (List ℕ)) table => involutiveTable table &&
      decide (close table p.1.1 = p.1.2)) Primrec.snd ?_)).to₂
  exact (Primrec.and.comp (involutiveTable_prim.comp Primrec.snd)
    ((Primrec.eq.comp (close_prim.comp Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).decide)).to₂

def decodePair (word : List ℕ) (allTables : List (List ℕ)) (previous current : ℕ) :
    Option Code :=
  (matchingTable (word.take (previous + 1)) (word.take current) allTables).map
    (fun table => (word.getD previous 0, table))

theorem decodePair_prim :
    Primrec₂ (fun (p : List ℕ × List (List ℕ)) (q : ℕ × ℕ) =>
      decodePair p.1 p.2 q.1 q.2) := by
  unfold decodePair
  let word := Primrec.fst.comp
    (Primrec.fst : Primrec (fun p : (List ℕ × List (List ℕ)) × (ℕ × ℕ) => p.1))
  let ts := Primrec.snd.comp
    (Primrec.fst : Primrec (fun p : (List ℕ × List (List ℕ)) × (ℕ × ℕ) => p.1))
  let previous := Primrec.fst.comp
    (Primrec.snd : Primrec (fun p : (List ℕ × List (List ℕ)) × (ℕ × ℕ) => p.2))
  let current := Primrec.snd.comp
    (Primrec.snd : Primrec (fun p : (List ℕ × List (List ℕ)) × (ℕ × ℕ) => p.2))
  exact (Primrec.option_map (matchingTable_prim.comp
    (Primrec.pair (Primrec.list_take.comp (Primrec.succ.comp previous) word)
      (Primrec.list_take.comp current word)) ts)
    (Primrec.pair (((Primrec.list_getD 0).comp word previous).comp Primrec.fst)
      Primrec.snd).to₂).to₂

def readStage (d n : ℕ) (word : List ℕ) : Option Code :=
  let allTables := tables d
  let lengths := pseudoLengths word allTables
  decodePair word allTables (lengths.getD (n - 1) 0) (lengths.getD n 0)

theorem readStage_prim :
    Primrec₂ (fun (p : ℕ × ℕ) word => readStage p.1 p.2 word) := by
  unfold readStage
  let word : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
  let ts := tables_prim.comp (Primrec.fst.comp
    (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1)))
  let n := Primrec.snd.comp
    (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1))
  let lengths := pseudoLengths_prim.comp word ts
  exact (decodePair_prim.comp (Primrec.pair word ts)
    (Primrec.pair ((Primrec.list_getD 0).comp lengths (Primrec.nat_sub.comp n (Primrec.const 1)))
      ((Primrec.list_getD 0).comp lengths n))).to₂

def query (p : ℕ × ℕ × List Code) : Option Code :=
  if p.2.2.length < p.2.1 then none
  else readStage p.1 p.2.1 (generate (p.2.2.take p.2.1))

theorem query_prim : Primrec query := by
  change Primrec (fun p : ℕ × ℕ × List Code =>
    if p.2.2.length < p.2.1 then none
    else readStage p.1 p.2.1 (generate (p.2.2.take p.2.1)))
  let size : Primrec (fun p : ℕ × ℕ × List Code => p.1) := Primrec.fst
  let n : Primrec (fun p : ℕ × ℕ × List Code => p.2.1) := Primrec.fst.comp Primrec.snd
  let input : Primrec (fun p : ℕ × ℕ × List Code => p.2.2) := Primrec.snd.comp Primrec.snd
  have hshort := Primrec.nat_lt.comp (Primrec.list_length.comp input) n
  have hsource := generate_prim.comp (Primrec.list_take.comp n input)
  have hread := readStage_prim.comp (Primrec.pair size n) hsource
  exact Primrec.ite (c := fun p : ℕ × ℕ × List Code => p.2.2.length < p.2.1)
    hshort (Primrec.const none) hread

theorem query_computable : Computable query := query_prim.to_comp

end Normalize

namespace Normalize

theorem reflect_append (table x y : List ℕ) :
    reflect table (x ++ y) = reflect table y ++ reflect table x := by
  simp [reflect]

theorem reflect_length (table x : List ℕ) :
    (reflect table x).length = x.length := by simp [reflect]

theorem reflect_twice (table : List ℕ) (x : List ℕ)
    (hinv : ∀ a ∈ x, table.getD (table.getD a 0) 0 = a) :
    reflect table (reflect table x) = x := by
  simp only [reflect, List.map_reverse, List.reverse_reverse, List.map_map]
  induction x with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [hinv a (by simp), ih (fun b hb => hinv b (by simp [hb]))]

theorem fixed_append_reflect (table x : List ℕ)
    (hinv : ∀ a ∈ x, table.getD (table.getD a 0) 0 = a) :
    reflect table (extend table x x.length) = extend table x x.length := by
  simp [extend, reflect_append, reflect_twice table x hinv]

theorem fixed_extension_eq (table x y : List ℕ) (hxy : x <+: y)
    (hy : reflect table y = y) (hsmall : y.length ≤ 2 * x.length) :
    y = extend table x (y.length - x.length) := by
  let k := y.length - x.length
  have hk : k ≤ x.length := by dsimp [k]; omega
  have hlen := hxy.length_le
  obtain ⟨s, hs⟩ := hxy
  have hslen : s.length = k := by simp [k, ← hs]
  have htake : y.take k = x.take k := by rw [← hs, List.take_append_of_le_length hk]
  have htail : (reflect table y).drop x.length = reflect table (y.take k) := by
    unfold reflect
    rw [List.map_take, List.reverse_take]
    simp only [List.length_map]
    have hx : y.length - k = x.length := by dsimp [k]; omega
    rw [hx]
  have htail' : s = reflect table (x.take k) := by
    rw [hy, htake, ← hs, List.drop_left] at htail
    exact htail
  exact hs.symm.trans (by rw [htail']; rfl)

private theorem findIdx_range_lt {p : ℕ → Bool} {n i : ℕ}
    (hi : i < n) (hp : p i = true) : (List.range n).findIdx p ≤ i := by
  have hi' : i < (List.range n).length := by simpa
  by_contra! h
  have hf := List.not_of_lt_findIdx (p := p) (xs := List.range n) h
  simp [hp] at hf

theorem close_property (table x : List ℕ)
    (hinv : ∀ a ∈ x, table.getD (table.getD a 0) 0 = a) :
    x <+: close table x ∧ reflect table (close table x) = close table x ∧
      ∀ y, x <+: y → reflect table y = y → (close table x).length ≤ y.length := by
  let p (i : ℕ) := reflect table (extend table x i) == extend table x i
  let i := (List.range (x.length + 1)).findIdx p
  have hi : i ≤ x.length :=
    findIdx_range_lt (by omega) (by simp [p, fixed_append_reflect table x hinv])
  have hi' : i < (List.range (x.length + 1)).length := by simp; omega
  have hfix := List.findIdx_getElem (p := p) (w := hi')
  have hfix' : p i = true := by simpa using hfix
  change x <+: extend table x i ∧ reflect table (extend table x i) = extend table x i ∧ _
  refine ⟨⟨_, rfl⟩, by simpa [p] using hfix', ?_⟩
  intro y hx hy
  have hlen : (extend table x i).length = x.length + i := by
    simp [extend, reflect_length, Nat.min_eq_left hi]
  change (extend table x i).length ≤ y.length
  by_cases hbig : 2 * x.length ≤ y.length
  · omega
  · have hxy := hx.length_le
    have heq := fixed_extension_eq table x y hx hy (by omega)
    have hp : p (y.length - x.length) = true := by
      unfold p
      rw [← heq, hy]
      simp
    have hle : i ≤ y.length - x.length := findIdx_range_lt (by omega) hp
    omega

end Normalize

namespace Normalize

def codeTable {d : ℕ} (σ : Fin d → Fin d) : List ℕ :=
  List.ofFn fun i => (σ i).val

def codeWord {d : ℕ} (word : List (Fin d)) : List ℕ :=
  word.map Fin.val

def antimorphism {d : ℕ} (σ : Fin d → Fin d) (word : List (Fin d)) :=
  (word.map σ).reverse

theorem codeWord_injective {d : ℕ} : Function.Injective (codeWord (d := d)) :=
  List.map_injective_iff.mpr Fin.val_injective

@[simp] theorem table_getD {d : ℕ} (σ : Fin d → Fin d) (i : Fin d) :
    (codeTable σ).getD i.val 0 = (σ i).val := by
  simp [codeTable, i.isLt]

theorem reflect_code {d : ℕ} (σ : Fin d → Fin d) (x : List (Fin d)) :
    reflect (codeTable σ) (codeWord x) = codeWord (antimorphism σ x) := by
  simp only [reflect, codeWord, antimorphism, List.map_reverse, List.map_map]
  congr 1
  apply List.map_inj_left.mpr
  intro i _
  exact table_getD σ i

def extendFin {d : ℕ} (σ : Fin d → Fin d) (x : List (Fin d)) (k : ℕ) :=
  x ++ antimorphism σ (x.take k)

theorem extend_code {d : ℕ} (σ : Fin d → Fin d) (x : List (Fin d)) (k : ℕ) :
    extend (codeTable σ) (codeWord x) k = codeWord (extendFin σ x k) := by
  unfold extend extendFin
  rw [show (codeWord x).take k = codeWord (x.take k) by simp [codeWord, List.map_take]]
  rw [reflect_code]
  simp [codeWord]

theorem code_double {d : ℕ} (σ : Fin d → Fin d) (hσ : Function.Involutive σ)
    (x : List (Fin d)) :
    ∀ z ∈ codeWord x, (codeTable σ).getD ((codeTable σ).getD z 0) 0 = z := by
  intro z hz
  change z ∈ x.map Fin.val at hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  rw [table_getD, table_getD, hσ u]

def IsClosure {d : ℕ} (σ : Fin d → Fin d) (x y : List (Fin d)) : Prop :=
  x <+: y ∧ antimorphism σ y = y ∧
    ∀ z, x <+: z → antimorphism σ z = z → y.length ≤ z.length

theorem close_code_iff {d : ℕ} (σ : Fin d → Fin d) (hσ : Function.Involutive σ)
    (x y : List (Fin d)) :
    close (codeTable σ) (codeWord x) = codeWord y ↔ IsClosure σ x y := by
  let c := close (codeTable σ) (codeWord x)
  change c = codeWord y ↔ _
  have hc : codeWord x <+: c ∧ reflect (codeTable σ) c = c ∧
      ∀ z, codeWord x <+: z → reflect (codeTable σ) z = z → c.length ≤ z.length :=
    close_property (codeTable σ) (codeWord x) (code_double σ hσ x)
  have hcsize : c.length ≤ 2 * x.length := by
    have hfix := fixed_append_reflect (codeTable σ) (codeWord x) (code_double σ hσ x)
    have h := hc.2.2 _ ⟨_, rfl⟩ hfix
    simpa [extend, reflect_length, codeWord, two_mul] using h
  constructor
  · intro heq
    rw [heq] at hc
    have hprefix : x <+: y := by
      apply List.prefix_iff_eq_take.mpr
      apply codeWord_injective
      simpa [codeWord, List.map_take] using List.prefix_iff_eq_take.mp hc.1
    have hpal := codeWord_injective ((reflect_code σ y).symm.trans hc.2.1)
    refine ⟨hprefix, hpal, ?_⟩
    intro z hz hp
    have h := hc.2.2 (codeWord z) (hz.map _) (by rw [reflect_code, hp])
    simpa [codeWord] using h
  · rintro ⟨hprefix, hpal, hminimal⟩
    have hyfix : reflect (codeTable σ) (codeWord y) = codeWord y := by
      rw [reflect_code, hpal]
    have hcle := hc.2.2 (codeWord y) (hprefix.map _) hyfix
    have hleft := fixed_extension_eq (codeTable σ) (codeWord x) c hc.1 hc.2.1
      (by simpa [codeWord] using hcsize)
    let k := c.length - x.length
    let z := extendFin σ x k
    have hcz : c = codeWord z := by
      rw [hleft]
      simpa [codeWord, z, k] using extend_code σ x k
    have hzfix : antimorphism σ z = z := codeWord_injective (by
      rw [← reflect_code, ← hcz, hc.2.1])
    have hzpre : x <+: z := ⟨_, rfl⟩
    have hzeq : z.length = y.length := Nat.le_antisymm
      (by simpa [hcz, codeWord] using hcle) (hminimal _ hzpre hzfix)
    have hright := fixed_extension_eq (codeTable σ) (codeWord x) (codeWord y)
      (hprefix.map _) hyfix (by simpa [hcz, hzeq, codeWord] using hcsize)
    rw [hleft, hright]
    congr 1
    simp [hcz, hzeq, codeWord]

end Normalize

namespace Normalize

theorem tableRows_spec (d k : ℕ) (t : List ℕ) :
    t ∈ (List.range k).foldl
      (fun rows _ => rows.flatMap fun row => (List.range d).map (fun i => i :: row)) [[]] ↔
      t.length = k ∧ ∀ i ∈ t, i < d := by
  induction k generalizing t with
  | zero => cases t <;> simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.mem_flatMap, List.mem_map, List.mem_range]
    cases t with
    | nil => simp
    | cons i row =>
      simp [ih, and_comm, and_left_comm]

theorem tables_spec (d : ℕ) (t : List ℕ) :
    t ∈ tables d ↔ t.length = d ∧ ∀ i ∈ t, i < d :=
  tableRows_spec d d t

theorem codeTable_mem {d : ℕ} (σ : Fin d → Fin d) : codeTable σ ∈ tables d :=
  (tables_spec d _).mpr ⟨by simp [codeTable], by
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact (σ j).isLt⟩

theorem involutiveTable_code {d : ℕ} (σ : Fin d → Fin d) :
    involutiveTable (codeTable σ) = true ↔ Function.Involutive σ := by
  unfold involutiveTable
  rw [beq_iff_eq]
  have hl : (codeTable σ).length = d := by simp [codeTable]
  have hentry (i : Fin d) (hi : i.val < (codeTable σ).length) :
      (codeTable σ)[i.val] = (σ i).val := by
    simp [codeTable]
  constructor
  · intro h i
    have hi : i.val < ((codeTable σ).map (fun j => (codeTable σ).getD j 0)).length := by
      simp [hl]
    have he := List.getElem_of_eq h hi
    rw [List.getElem_map, List.getElem_range] at he
    rw [hentry i (by simp [hl]), table_getD] at he
    exact Fin.ext he
  · intro h
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let j : Fin d := ⟨i, by simpa [hl] using hi⟩
      rw [List.getElem_map, List.getElem_range]
      change (codeTable σ).getD ((codeTable σ)[j.val]'(by simp [hl])) 0 = j.val
      rw [hentry j (by simp [hl]), table_getD, h j]

def tableFunction {d : ℕ} (t : List ℕ) (ht : t ∈ tables d) : Fin d → Fin d :=
  fun i => ⟨t[i.val]'(by simp [(tables_spec d t).mp ht |>.1]),
    (tables_spec d t).mp ht |>.2 _ (List.getElem_mem _)⟩

theorem tableFunction_code {d : ℕ} (t : List ℕ) (ht : t ∈ tables d) :
    codeTable (tableFunction t ht) = t := by
  apply List.ext_getElem
  · simp [codeTable, (tables_spec d t).mp ht |>.1]
  · intro i hi hj
    simp [codeTable, tableFunction]

end Normalize

namespace Normalize

def wordPrefix {d : ℕ} (u : ℕ → Fin d) (length : ℕ) : List (Fin d) :=
  List.ofFn (fun i : Fin length => u i.val)

@[simp] theorem wordPrefix_length {d : ℕ} (u : ℕ → Fin d) (l : ℕ) :
    (wordPrefix u l).length = l := by simp [wordPrefix]

theorem wordPrefix_take {d : ℕ} (u : ℕ → Fin d) {a b : ℕ} (hab : a ≤ b) :
    (wordPrefix u b).take a = wordPrefix u a := by
  apply List.ext_getElem
  · simp [hab]
  · intro i hi hj
    simp [wordPrefix]

theorem getD_wordPrefix {d : ℕ} (u : ℕ → Fin d) {i l : ℕ} (h : i < l) :
    (codeWord (wordPrefix u l)).getD i 0 = (u i).val := by
  simp [codeWord, wordPrefix, h]

theorem findFirst_spec {α : Type*} (xs : List α) (p : α → Bool) :
    (∀ x, xs[xs.findIdx p]? = some x → x ∈ xs ∧ p x = true) ∧
    ((xs[xs.findIdx p]?).isSome = true ↔ ∃ x ∈ xs, p x = true) := by
  constructor
  · intro x h
    exact ⟨List.mem_of_getElem? h, List.findIdx_of_getElem?_eq_some h⟩
  · simp [List.findIdx_lt_length]

def PseudoLength {d : ℕ} (u : ℕ → Fin d) (l : ℕ) : Prop :=
  ∃ σ : Fin d → Fin d, Function.Involutive σ ∧
    antimorphism σ (wordPrefix u l) = wordPrefix u l

theorem certifies_iff {d : ℕ} (σ : Fin d → Fin d) (word : List (Fin d)) :
    certifies (codeWord word) (codeTable σ) = true ↔
      Function.Involutive σ ∧ antimorphism σ word = word := by
  simp only [certifies, Bool.and_eq_true, decide_eq_true_eq, involutiveTable_code, reflect_code]
  exact and_congr_right fun _ => codeWord_injective.eq_iff

theorem firstValid_prefix_iff {d : ℕ} (u : ℕ → Fin d) (l : ℕ) :
    (firstValid (codeWord (wordPrefix u l)) (tables d)).isSome = true ↔ PseudoLength u l := by
  rw [firstValid, (findFirst_spec (tables d) _).2]
  constructor
  · rintro ⟨t, ht, hcert⟩
    exact ⟨tableFunction t ht, (certifies_iff _ _).mp (by simpa [tableFunction_code] using hcert)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨codeTable σ, codeTable_mem σ, (certifies_iff _ _).mpr hσ⟩

theorem take_code {d : ℕ} (u : ℕ → Fin d) {a b : ℕ} (h : a ≤ b) :
    (codeWord (wordPrefix u b)).take a = codeWord (wordPrefix u a) := by
  rw [codeWord, ← List.map_take, wordPrefix_take u h]
  rfl

theorem pseudoCandidate_iff {d : ℕ} (u : ℕ → Fin d) {l b : ℕ} (h : l ≤ b) :
    pseudoCandidate (codeWord (wordPrefix u b)) (tables d) l = some l ↔ PseudoLength u l := by
  rw [pseudoCandidate, take_code u h]
  split <;> rename_i hcase
  · simp [(firstValid_prefix_iff u l).mp hcase]
  · have hn : ¬ PseudoLength u l := fun hp => hcase ((firstValid_prefix_iff u l).mpr hp)
    simp [hn]

theorem pseudoLengths_prefix {d : ℕ} (u : ℕ → Fin d) {a b : ℕ} (h : a ≤ b) :
    pseudoLengths (codeWord (wordPrefix u a)) (tables d) <+:
      pseudoLengths (codeWord (wordPrefix u b)) (tables d) := by
  simp only [pseudoLengths, codeWord, List.length_map, wordPrefix_length]
  let f := pseudoCandidate (codeWord (wordPrefix u a)) (tables d)
  let g := pseudoCandidate (codeWord (wordPrefix u b)) (tables d)
  have he : (List.range (a + 1)).filterMap f = (List.range (a + 1)).filterMap g := by
    apply List.filterMap_congr
    intro k hk
    have hka : k ≤ a := by simpa using Nat.le_of_lt_succ (List.mem_range.mp hk)
    unfold f g pseudoCandidate
    rw [take_code u hka, take_code u (hka.trans h)]
  change (List.range (a + 1)).filterMap f <+: (List.range (b + 1)).filterMap g
  rw [he]
  have rangePrefix (m n : ℕ) (hm : m ≤ n) : List.range m <+: List.range n := by
    induction n with
    | zero => simp_all
    | succ n ih =>
      by_cases hn : m ≤ n
      · exact (ih hn).trans (by rw [List.range_succ]; exact List.prefix_append _ _)
      · have heq : m = n + 1 := by omega
        rw [heq]
  exact (rangePrefix _ _ (Nat.succ_le_succ h)).filterMap _

theorem pseudoLengths_sorted (word : List ℕ) (ts : List (List ℕ)) :
    (pseudoLengths word ts).SortedLT := by
  unfold pseudoLengths pseudoCandidate
  rw [show (fun k => if (firstValid (word.take k) ts).isSome then some k else none) =
      Option.guard (fun k => (firstValid (word.take k) ts).isSome) by rfl,
    List.filterMap_eq_filter]
  exact ((List.sortedLT_range _).pairwise.filter _).sortedLT

theorem pseudoLengths_mem {d : ℕ} (u : ℕ → Fin d) (l b : ℕ) :
    l ∈ pseudoLengths (codeWord (wordPrefix u b)) (tables d) ↔ l ≤ b ∧ PseudoLength u l := by
  rw [pseudoLengths, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hval⟩
    have hkb : k ≤ b := by simpa [codeWord] using Nat.le_of_lt_succ (List.mem_range.mp hk)
    have he : k = l := by
      unfold pseudoCandidate at hval
      split at hval <;> simp_all
    subst k
    exact ⟨hkb, (pseudoCandidate_iff u hkb).mp hval⟩
  · rintro ⟨hl, hp⟩
    exact ⟨l, by simp [codeWord, Nat.lt_succ_of_le hl], (pseudoCandidate_iff u hl).mpr hp⟩

theorem pseudoLengths_at_stage {d : ℕ} (u : ℕ → Fin d) (lengths : ℕ → ℕ)
    (hmono : StrictMono lengths) (hex : ∀ l, PseudoLength u l ↔ ∃ i, lengths i = l)
    (n : ℕ) :
    pseudoLengths (codeWord (wordPrefix u (lengths n))) (tables d) =
      List.ofFn (fun i : Fin (n + 1) => lengths i.val) := by
  apply (pseudoLengths_sorted _ _).eq_of_mem_iff
  · exact List.sortedLT_ofFn_iff.mpr (fun _ _ h => hmono h)
  · intro l
    rw [pseudoLengths_mem, hex, List.mem_ofFn]
    constructor
    · rintro ⟨hle, i, rfl⟩
      have hi : i ≤ n := hmono.le_iff_le.mp hle
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hmono.monotone (Nat.le_of_lt_succ i.isLt), i.val, rfl⟩

end Normalize

theorem index_le_of_monotone_coverage (raw normalized : ℕ → ℕ)
    (hraw : StrictMono raw) (hnorm : StrictMono normalized)
    (hcover : ∀ n, ∃ i, normalized i = raw n) :
    ∀ n i, normalized i = raw n → n ≤ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    obtain ⟨j, hj⟩ := hcover n
    have hji : j < i := by
      apply hnorm.lt_iff_lt.mp
      rw [hj, hi]
      exact hraw (Nat.lt_succ_self n)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih j hj) hji)

theorem normalized_stage_visible (raw normalized : ℕ → ℕ)
    (hraw : StrictMono raw) (hnorm : StrictMono normalized)
    (hcover : ∀ n, ∃ i, normalized i = raw n) (n : ℕ) :
    normalized n ≤ raw n := by
  obtain ⟨i, hi⟩ := hcover n
  rw [← hi]
  exact hnorm.monotone (index_le_of_monotone_coverage raw normalized hraw hnorm hcover n i hi)

theorem closure_test_bounded {α : Type*} (θ : List α → List α)
    (input output : List α)
    (h : ∀ y, input <+: y → θ y = y → y.length < output.length → False) :
    ∀ y, input <+: y → θ y = y → output.length ≤ y.length := by
  intro y hx hy
  exact Nat.le_of_not_gt (h y hx hy)

namespace Normalize

open D5.S1.Words.Palindromes.PseudopalindromicNormalization in
def fromLetters {d : ℕ} (σ : Fin d → Fin d) (hσ : Function.Involutive σ) :
    InvAntimorphism (Fin d) where
  toFun := antimorphism σ
  map_append x y := by simp [antimorphism]
  involutive x := by simp [antimorphism, List.map_reverse, List.map_map, hσ]

open D5.S1.Words.Palindromes.PseudopalindromicNormalization in
theorem toLetters_involutive {d : ℕ} (σ : InvAntimorphism (Fin d)) :
    Function.Involutive (fun i => σ.perm i) :=
  σ.letterInvolutive

open D5.S1.Words.Palindromes.PseudopalindromicNormalization in
theorem toLetters_map {d : ℕ} (σ : InvAntimorphism (Fin d)) (w : List (Fin d)) :
    antimorphism (fun i => σ.perm i) w = σ.toFun w :=
  (σ.map_word w).symm

def Generates {d : ℕ} (δ : ℕ → Fin d) (σ : ℕ → Fin d → Fin d)
    (u : ℕ → Fin d) (W : ℕ → List (Fin d)) : Prop :=
  W 0 = [] ∧ (∀ n, IsClosure (σ (n + 1)) (W n ++ [δ (n + 1)]) (W (n + 1))) ∧
  ∀ n, W n = wordPrefix u (W n).length

theorem stage_grows {d : ℕ} {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    {u : ℕ → Fin d} {W : ℕ → List (Fin d)} (hg : Generates δ σ u W) :
    StrictMono (fun n => (W n).length) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := (hg.2.1 i).1.length_le
  simp only [List.length_append, List.length_singleton] at h
  exact h

open D5.S1.Words.Palindromes.PseudopalindromicNormalization in
theorem normalized_exists {d : ℕ} {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    {u : ℕ → Fin d} {W : ℕ → List (Fin d)} (hinv : ∀ n, Function.Involutive (σ n))
    (hg : Normalize.Generates δ σ u W) :
    ∃ δ' σ' V, Normalize.Generates δ' σ' u V ∧
      (∀ n, Function.Involutive (σ' n)) ∧
      (∀ l, PseudoLength u l → ∃ i, V i = wordPrefix u l) := by
  let Θ := fun n => fromLetters (σ n) (hinv n)
  have hg' : D5.S1.Words.Palindromes.PseudopalindromicNormalization.Generates δ Θ u W := hg
  obtain ⟨δ', Θ', V, hv, hn⟩ :=
    D5.S1.Words.Palindromes.PseudopalindromicNormalization.Generates.normalization_exists hg'
  let τ := fun n i => (Θ' n).perm i
  refine ⟨δ', τ, V, ⟨hv.1, ?_, hv.2.2⟩, fun n => toLetters_involutive (Θ' n), ?_⟩
  · intro n
    change Normalize.IsClosure (fun i => (Θ' (n + 1)).perm i)
      (V n ++ [δ' (n + 1)]) (V (n + 1))
    simp only [Normalize.IsClosure, toLetters_map]
    exact hv.2.1 n
  · rintro l ⟨ψ, hinvψ, hfix⟩
    exact hn l ⟨fromLetters ψ hinvψ, hfix⟩

def inputCodes {d : ℕ} (δ : ℕ → Fin d) (σ : ℕ → Fin d → Fin d) (n : ℕ) :
    List Code := List.ofFn (fun i : Fin n => ((δ (i.val + 1)).val, codeTable (σ (i.val + 1))))

theorem generate_input {d : ℕ} {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    {u : ℕ → Fin d} {W : ℕ → List (Fin d)} (hinv : ∀ n, Function.Involutive (σ n))
    (hg : Generates δ σ u W) (n : ℕ) :
    generate (inputCodes δ σ n) = codeWord (W n) := by
  induction n with
  | zero => simp [generate, inputCodes, hg.1, codeWord]
  | succ n ih =>
    have hc := (close_code_iff (σ (n + 1)) (hinv (n + 1)) _ _).mpr (hg.2.1 n)
    unfold generate inputCodes at *
    rw [List.ofFn_succ_last, List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, ih, List.foldl_cons, List.foldl_nil]
    simpa [write, codeWord, List.map_append] using hc

theorem matchingTable_exists {d : ℕ} (x y : List (Fin d))
    (hex : ∃ σ : Fin d → Fin d, Function.Involutive σ ∧ IsClosure σ x y) :
    ∃ σ : Fin d → Fin d, Function.Involutive σ ∧ IsClosure σ x y ∧
      matchingTable (codeWord x) (codeWord y) (tables d) = some (codeTable σ) := by
  let p := fun t => involutiveTable t && decide (close t (codeWord x) = codeWord y)
  obtain ⟨σ, hσ, hc⟩ := hex
  have hp : p (codeTable σ) = true := by
    simp only [p, Bool.and_eq_true, decide_eq_true_eq, involutiveTable_code]
    exact ⟨hσ, (close_code_iff σ hσ _ _).mpr hc⟩
  have hsome := (findFirst_spec (tables d) p).2.mpr ⟨codeTable σ, codeTable_mem σ, hp⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  have hs := (findFirst_spec (tables d) p).1 t ht
  let τ := tableFunction t hs.1
  have hcode : codeTable τ = t := tableFunction_code t hs.1
  have htest : p (codeTable τ) = true := by rw [hcode]; exact hs.2
  simp only [p, Bool.and_eq_true, decide_eq_true_eq, involutiveTable_code] at htest
  refine ⟨τ, htest.1, (close_code_iff τ htest.1 _ _).mp htest.2, ?_⟩
  simpa [matchingTable, p, hcode] using ht

end Normalize

namespace Normalize

theorem prefix_succ {d : ℕ} (u : ℕ → Fin d) (n : ℕ) :
    wordPrefix u (n + 1) = wordPrefix u n ++ [u n] := by
  unfold wordPrefix
  rw [List.ofFn_succ_last]
  rfl

theorem stage_pseudo {d : ℕ} {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    {u : ℕ → Fin d} {W : ℕ → List (Fin d)}
    (hs : ∀ n, Function.Involutive (σ n)) (hw : Generates δ σ u W) (i : ℕ) :
    PseudoLength u (W i).length := by
  refine ⟨σ i, hs i, ?_⟩
  rw [← hw.2.2 i]
  cases i with
  | zero => simp [hw.1, antimorphism]
  | succ i => exact (hw.2.1 i).2.1

theorem observed_lengths {d : ℕ} (u : ℕ → Fin d) (lengths : ℕ → ℕ)
    (hmono : StrictMono lengths) (he : ∀ l, PseudoLength u l ↔ ∃ i, lengths i = l)
    {n bound : ℕ} (h : lengths n ≤ bound) {i : ℕ} (hi : i ≤ n) :
    (pseudoLengths (codeWord (wordPrefix u bound)) (tables d)).getD i 0 = lengths i := by
  have hp := pseudoLengths_prefix u h
  rw [pseudoLengths_at_stage u lengths hmono he n] at hp
  have hil : i < (List.ofFn (fun i : Fin (n + 1) => lengths i.val)).length := by
    simp [Nat.lt_succ_of_le hi]
  have hindex : i < (pseudoLengths (codeWord (wordPrefix u bound)) (tables d)).length :=
    lt_of_lt_of_le hil hp.length_le
  calc
    _ = (pseudoLengths (codeWord (wordPrefix u bound)) (tables d))[i] :=
      List.getD_eq_getElem _ 0 hindex
    _ = (List.ofFn (fun i : Fin (n + 1) => lengths i.val))[i] := (hp.getElem hil).symm
    _ = lengths i := by rw [List.getElem_ofFn]

theorem matching_step {d : ℕ} {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    {u : ℕ → Fin d} {V : ℕ → List (Fin d)} (hσ : ∀ n, Function.Involutive (σ n))
    (hv : Generates δ σ u V) (n : ℕ) :
    ∃ τ : Fin d → Fin d, Function.Involutive τ ∧
      IsClosure τ (V n ++ [u (V n).length]) (V (n + 1)) ∧
      matchingTable (codeWord (wordPrefix u ((V n).length + 1)))
        (codeWord (wordPrefix u (V (n + 1)).length)) (tables d) = some (codeTable τ) := by
  have hold := hv.2.1 n
  have hprefix := (List.prefix_iff_eq_take.mp hold.1)
  have hle : (V n).length + 1 ≤ (V (n + 1)).length :=
    stage_grows hv (Nat.lt_succ_self n)
  have hinput :
      V n ++ [δ (n + 1)] = wordPrefix u ((V n).length + 1) := by
    simp only [List.length_append, List.length_singleton] at hprefix
    calc
      _ = (V (n + 1)).take ((V n).length + 1) := hprefix
      _ = (wordPrefix u (V (n + 1)).length).take ((V n).length + 1) :=
        congrArg (List.take ((V n).length + 1)) (hv.2.2 (n + 1))
      _ = _ := wordPrefix_take u hle
  have hrewrite : V n ++ [u (V n).length] = wordPrefix u ((V n).length + 1) := by
    rw [prefix_succ, ← hv.2.2 n]
  have hc : IsClosure (σ (n + 1)) (wordPrefix u ((V n).length + 1))
      (wordPrefix u (V (n + 1)).length) := by
    rwa [← hinput, ← hv.2.2 (n + 1)]
  obtain ⟨τ, ht, hclosure, hmatch⟩ := matchingTable_exists _ _
    ⟨σ (n + 1), hσ (n + 1), hc⟩
  exact ⟨τ, ht, by rwa [hrewrite, hv.2.2 (n + 1)], hmatch⟩

theorem query_at_stage {d : ℕ} {u : ℕ → Fin d} {W V : ℕ → List (Fin d)}
    {δ : ℕ → Fin d} {σ : ℕ → Fin d → Fin d}
    (hinv : ∀ n, Function.Involutive (σ n)) (hw : Generates δ σ u W)
    (hs : StrictMono (fun i => (V i).length))
    (he : ∀ l, PseudoLength u l ↔ ∃ i, (V i).length = l)
    (hvisible : ∀ n, (V n).length ≤ (W n).length)
    (n : ℕ) (τ : Fin d → Fin d)
    (hmatch : matchingTable (codeWord (wordPrefix u ((V n).length + 1)))
      (codeWord (wordPrefix u (V (n + 1)).length)) (tables d) = some (codeTable τ)) :
    query (d, n + 1, inputCodes δ σ (n + 1)) = some ((u (V n).length).val, codeTable τ) := by
  have hlength : (inputCodes δ σ (n + 1)).length = n + 1 := by simp [inputCodes]
  have ht : List.take (n + 1) (inputCodes δ σ (n + 1)) = inputCodes δ σ (n + 1) :=
    List.take_of_length_le hlength.le
  have hnext := hvisible (n + 1)
  have hprev : (V n).length + 1 ≤ (W (n + 1)).length :=
    (hs (Nat.lt_succ_self n)).trans_le hnext
  unfold query
  simp only [hlength, lt_self_iff_false, ite_false, ht, generate_input hinv hw]
  rw [hw.2.2 (n + 1)]
  simp only [readStage, Nat.add_sub_cancel]
  rw [observed_lengths u _ hs he hnext (Nat.le_succ n),
    observed_lengths u _ hs he hnext (le_refl (n + 1))]
  unfold decodePair
  rw [take_code u hprev, take_code u hnext,
    getD_wordPrefix u (Nat.lt_of_succ_le hprev), hmatch]
  rfl

theorem normalization_with_query :
    ∃ query' : ℕ × ℕ × List Code → Option Code, Computable query' ∧
      ∀ (d : ℕ) (δ : ℕ → Fin d) (σ : ℕ → Fin d → Fin d)
        (u : ℕ → Fin d) (W : ℕ → List (Fin d)),
        (∀ n, Function.Involutive (σ n)) → Generates δ σ u W →
        ∃ δ' σ' V, (∀ n, Function.Involutive (σ' n)) ∧ Generates δ' σ' u V ∧
          (∀ l, PseudoLength u l → ∃ i, V i = wordPrefix u l) ∧
          ∀ n, ∃ k, query' (d, n + 1, inputCodes δ σ k) =
              some ((δ' (n + 1)).val, codeTable (σ' (n + 1))) ∧
              ∀ j < k, query' (d, n + 1, inputCodes δ σ j) = none := by
  classical
  refine ⟨query, query_computable, ?_⟩
  intro d δ σ u W hσ hw
  obtain ⟨ε, ψ, V, hv, hψ, hnorm⟩ := normalized_exists hσ hw
  have hs := stage_grows hv
  have he (l : ℕ) : PseudoLength u l ↔ ∃ i, (V i).length = l := by
    constructor
    · intro hl
      obtain ⟨i, hi⟩ := hnorm l hl
      exact ⟨i, by rw [hi, wordPrefix_length]⟩
    · rintro ⟨i, rfl⟩
      exact stage_pseudo hψ hv i
  have hvisible := normalized_stage_visible
    (fun i => (W i).length) (fun i => (V i).length) (stage_grows hw) hs
    (fun i => (he _).mp (stage_pseudo hσ hw i))
  let chosen (n : ℕ) := Classical.choose (matching_step hψ hv n)
  have hchosen (n : ℕ) := Classical.choose_spec (matching_step hψ hv n)
  refine ⟨fun n => u (V (n - 1)).length, fun n => chosen (n - 1), V,
    fun n => (hchosen (n - 1)).1, ⟨hv.1, ?_, hv.2.2⟩, hnorm, ?_⟩
  · intro n
    simpa only [Nat.add_sub_cancel] using (hchosen n).2.1
  · intro n
    refine ⟨n + 1, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using
        query_at_stage hσ hw hs he hvisible n (chosen n) (hchosen n).2.2
    · intro j hj
      simp [query, inputCodes, hj]

end Normalize
