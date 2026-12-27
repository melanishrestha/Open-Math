local reader = arg[1]
local columns = pandoc.ReaderOptions {columns = 72}
local options = pandoc.WriterOptions {html_math_method = 'mathml', wrap_text = 'none'}

for request in io.lines() do
  local mode, size = request:match('^(%a+) (%d+)$')
  size = assert(tonumber(size))
  local input = size == 0 and '' or assert(io.read(size))
  assert(#input == size)
  local output
  if mode == 'read' then
    output = pandoc.write(pandoc.read(input, reader, columns), 'json')
  else
    assert(mode == 'render')
    output = pandoc.write(pandoc.read(input, 'json'), 'html5', options)
  end
  io.stderr:flush()
  io.write(#output, '\n', output)
  io.flush()
end
