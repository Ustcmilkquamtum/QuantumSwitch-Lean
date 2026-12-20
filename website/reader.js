(() => {
  'use strict'
  const groups = [...document.querySelectorAll('.group')]
  const rows = [...document.querySelectorAll('.result')]
  const controls = document.querySelector('.filters')
  const filters = [...controls.querySelectorAll('[data-filter]')]
  const input = controls.querySelector('input')
  const count = document.querySelector('.count')
  const empty = document.querySelector('.empty')
  let filter = 'all'
  const normalize = s => s.toLowerCase().replace(/[._·\s-]+/g,' ').trim()
  const ids = rows.map(row => normalize(row.dataset.key))
  const terms = rows.map(row => normalize(row.textContent + ' ' + row.dataset.key))
  const update = () => {
    const query = normalize(input.value)
    const byNumber = /^(?:[pa] )?(?:[tc]\d+|s\d+ (?:\d+|haar))$/.test(query)
    let n = 0
    filters.forEach(b => b.setAttribute('aria-pressed', String(b.dataset.filter === filter)))
    rows.forEach((row,i) => {
      const matches = byNumber ? ids[i] === query || ids[i].slice(2) === query :
        terms[i].includes(query)
      row.hidden = (filter !== 'all' && row.dataset.key[0] !== filter) || !matches
      if (!row.hidden) n++
    })
    groups.forEach(group => {group.hidden = !group.querySelector('.result:not([hidden])')})
    empty.hidden = n > 0
    count.textContent = n + ' of ' + rows.length + ' results'
  }
  const reset = () => {filter='all'; input.value=''; update()}
  const openTarget = id => {
    const row = document.getElementById(id)
    if (!row || !row.classList.contains('result')) return
    if (row.hidden) reset()
    row.open = true
    row.querySelector('summary').focus({preventScroll:true})
    row.scrollIntoView({block:'start'})
  }
  controls.hidden = false
  filters.forEach(button => button.addEventListener('click', () => {
    filter = button.dataset.filter
    update()
  }))
  input.addEventListener('input',update)
  document.querySelector('#reset').addEventListener('click', () => {reset(); input.focus()})
  window.addEventListener('hashchange', () => openTarget(location.hash.slice(1)))
  document.querySelectorAll('a[href^="#"]').forEach(link => link.addEventListener('click', () => {
    if (link.hash === location.hash) openTarget(link.hash.slice(1))
  }))
  update()
  openTarget(location.hash.slice(1))
  let opened = []
  window.addEventListener('beforeprint', () => {
    opened = rows.filter(row => !row.hidden && !row.open)
    opened.forEach(row => {row.open = true})
  })
  window.addEventListener('afterprint', () => {opened.forEach(row => {row.open = false})})
})()
